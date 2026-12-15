using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Globalization;
using System.IO;
using System.Numerics;
using System.Text;

namespace QrrBtnBenchmarks
{
    internal struct AffinePoint
    {
        public readonly int X;
        public readonly int Y;
        public readonly bool IsInfinity;

        public AffinePoint(int x, int y, bool isInfinity)
        {
            X = x;
            Y = y;
            IsInfinity = isInfinity;
        }

        public static AffinePoint Infinity()
        {
            return new AffinePoint(0, 0, true);
        }
    }

    internal struct TupleKey : IEquatable<TupleKey>
    {
        public readonly int X;
        public readonly int Y;

        public TupleKey(int x, int y)
        {
            X = x;
            Y = y;
        }

        public bool Equals(TupleKey other)
        {
            return X == other.X && Y == other.Y;
        }

        public override bool Equals(object obj)
        {
            if (obj is TupleKey)
            {
                return Equals((TupleKey)obj);
            }
            return false;
        }

        public override int GetHashCode()
        {
            unchecked
            {
                return (X * 397) ^ Y;
            }
        }
    }

    internal struct Cyclo3
    {
        public readonly long C0;
        public readonly long C1;
        public readonly long C2;

        public Cyclo3(long c0, long c1, long c2)
        {
            C0 = c0;
            C1 = c1;
            C2 = c2;
        }

        public static Cyclo3 Add(Cyclo3 a, Cyclo3 b)
        {
            return new Cyclo3(a.C0 + b.C0, a.C1 + b.C1, a.C2 + b.C2);
        }

        public static Cyclo3 Mul(Cyclo3 a, Cyclo3 b)
        {
            return new Cyclo3(
                a.C0 * b.C0 + a.C1 * b.C2 + a.C2 * b.C1,
                a.C0 * b.C1 + a.C1 * b.C0 + a.C2 * b.C2,
                a.C0 * b.C2 + a.C1 * b.C1 + a.C2 * b.C0
            );
        }
    }

    internal struct CosetElem
    {
        public readonly int K;
        public readonly int X;
        public readonly int CanonicalX;
        public readonly int[] Ys;

        public CosetElem(int k, int x, int canonicalX, int[] ys)
        {
            K = k;
            X = x;
            CanonicalX = canonicalX;
            Ys = ys;
        }
    }

    internal struct DpllResult
    {
        public readonly long Count;
        public readonly long NodesVisited;
        public readonly double ElapsedMs;

        public DpllResult(long count, long nodesVisited, double elapsedMs)
        {
            Count = count;
            NodesVisited = nodesVisited;
            ElapsedMs = elapsedMs;
        }
    }

    internal sealed class SplitMix64
    {
        private ulong _state;

        public SplitMix64(ulong seed)
        {
            _state = seed;
        }

        public ulong NextU64()
        {
            ulong z = (_state += 0x9E3779B97F4A7C15UL);
            z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9UL;
            z = (z ^ (z >> 27)) * 0x94D049BB133111EBUL;
            return z ^ (z >> 31);
        }

        public int NextInt(int upperExclusive)
        {
            return (int)(NextU64() % (ulong)upperExclusive);
        }
    }

    internal static class Program
    {
        private const ulong BENCH_SEED = 20261214UL;

        private static int Main(string[] args)
        {
            try
            {
                string outDir = (args != null && args.Length > 0 && !string.IsNullOrEmpty(args[0]))
                    ? args[0]
                    : "benchmarks";
                if (!Directory.Exists(outDir))
                {
                    Directory.CreateDirectory(outDir);
                }

                Console.WriteLine("=== QRR-RNS Native C#/.NET Benchmark Suite (seed=20261214) ===");
                RunSurjectivityExperiment(Path.Combine(outDir, "results_surjectivity.csv"));
                RunDpllExactCountExperiment(Path.Combine(outDir, "results_dpll_counts.csv"));
                RunGateAndTreewidthExperiment(Path.Combine(outDir, "results_gate_treewidth.csv"));
                Console.WriteLine("ALL BENCHMARKS COMPLETED WITH ZERO DISCREPANCIES.");
                return 0;
            }
            catch (Exception ex)
            {
                Console.Error.WriteLine("BENCHMARK FAILED: " + ex.ToString());
                return 1;
            }
        }

        private static int ModPos(long a, int m)
        {
            long r = a % m;
            if (r < 0) r += m;
            return (int)r;
        }

        private static long ModPosL(long a, long m)
        {
            long r = a % m;
            if (r < 0) r += m;
            return r;
        }

        private static int ModInv(int a, int p)
        {
            int t = 0;
            int newT = 1;
            int r = p;
            int newR = ModPos(a, p);
            while (newR != 0)
            {
                int q = r / newR;
                int tmpT = t - q * newT;
                t = newT;
                newT = tmpT;
                int tmpR = r - q * newR;
                r = newR;
                newR = tmpR;
            }
            if (r > 1) throw new InvalidOperationException("Not invertible mod p.");
            if (t < 0) t += p;
            return t;
        }

        private static AffinePoint EcAdd(AffinePoint P, AffinePoint Q, int p)
        {
            if (P.IsInfinity) return Q;
            if (Q.IsInfinity) return P;
            if (P.X == Q.X)
            {
                if (ModPos((long)P.Y + Q.Y, p) == 0)
                {
                    return AffinePoint.Infinity();
                }
                long num = ModPos(3L * P.X * P.X, p);
                long den = ModInv(ModPos(2L * P.Y, p), p);
                long lam = ModPos(num * den, p);
                int xr = ModPos(lam * lam - 2L * P.X, p);
                int yr = ModPos(lam * (P.X - xr) - P.Y, p);
                return new AffinePoint(xr, yr, false);
            }
            else
            {
                long num = ModPos((long)Q.Y - P.Y, p);
                long den = ModInv(ModPos((long)Q.X - P.X, p), p);
                long lam = ModPos(num * den, p);
                int xr = ModPos(lam * lam - P.X - Q.X, p);
                int yr = ModPos(lam * (P.X - xr) - P.Y, p);
                return new AffinePoint(xr, yr, false);
            }
        }

        private static List<AffinePoint> EnumerateCurvePoints(int p, out Dictionary<int, int[]> yByX)
        {
            yByX = new Dictionary<int, int[]>();
            List<AffinePoint> pts = new List<AffinePoint>();
            Dictionary<int, List<int>> buckets = new Dictionary<int, List<int>>();
            for (int y = 0; y < p; y++)
            {
                int lhs = ModPos((long)y * y, p);
                List<int> ys;
                if (!buckets.TryGetValue(lhs, out ys))
                {
                    ys = new List<int>();
                    buckets[lhs] = ys;
                }
                ys.Add(y);
            }
            for (int x = 0; x < p; x++)
            {
                int rhs = ModPos((long)x * x * x + 7L, p);
                List<int> ys;
                if (buckets.TryGetValue(rhs, out ys))
                {
                    ys.Sort();
                    yByX[x] = ys.ToArray();
                    for (int i = 0; i < ys.Count; i++)
                    {
                        pts.Add(new AffinePoint(x, ys[i], false));
                    }
                }
            }
            return pts;
        }

        private static int FindCanonicalBeta(int p)
        {
            for (int b = 2; b < p; b++)
            {
                if (ModPos((long)b * b * b, p) == 1)
                {
                    return b;
                }
            }
            throw new InvalidOperationException("No nontrivial cube root of unity mod " + p);
        }

        private static bool CheckCosetsDisjoint(int p, int beta, int X)
        {
            int beta2 = ModPos((long)beta * beta, p);
            HashSet<int> seen = new HashSet<int>();
            for (int x = 1; x < X; x++)
            {
                int[] xs = new int[] { x, ModPos((long)beta * x, p), ModPos((long)beta2 * x, p) };
                for (int k = 0; k < 3; k++)
                {
                    if (!seen.Add(xs[k]))
                    {
                        return false;
                    }
                }
            }
            return true;
        }

        // =====================================================================
        // Experiment 1: Surjectivity & Compression across Primes p = 7 (mod 12)
        // =====================================================================
        private static void RunSurjectivityExperiment(string csvPath)
        {
            int[] primes = new int[] { 43, 67, 79, 103, 127, 139, 151, 163, 199, 211, 223, 271 };
            StringBuilder sb = new StringBuilder();
            sb.AppendLine("p,group_order,beta,m,X,cosets_disjoint,ord_fb_xcoords,mixed_fb_xcoords,ord_fb_points,mixed_fb_points,ord_targets_covered,ord_coverage,ord_mean_mult,mixed_targets_covered,mixed_coverage,mixed_mean_mult,coverage_gain_ratio");

            for (int idx = 0; idx < primes.Length; idx++)
            {
                int p = primes[idx];
                Dictionary<int, int[]> yByX;
                List<AffinePoint> affPts = EnumerateCurvePoints(p, out yByX);
                int groupOrder = affPts.Count + 1;
                int beta = FindCanonicalBeta(p);

                // Find largest X <= 18 such that 3 cosets of (0, X) are disjoint mod p.
                int xMaxDisjoint = 2;
                for (int cand = 3; cand <= 18 && cand < p; cand++)
                {
                    if (CheckCosetsDisjoint(p, beta, cand))
                    {
                        xMaxDisjoint = cand;
                    }
                    else
                    {
                        break;
                    }
                }

                // Choose two disjoint factor-base sizes for m = 3:
                // X_small demonstrates compression / sub-threshold ordinary rescue;
                // X_high demonstrates high-coverage near or past mixed threshold.
                int xSmall = Math.Max(4, Math.Min(xMaxDisjoint, (int)Math.Ceiling(Math.Pow(p / 2.2, 1.0 / 3.0)) + 1));
                int xHigh = Math.Min(xMaxDisjoint, Math.Max(xSmall + 1, (int)Math.Ceiling(Math.Pow(6.0 * p, 1.0 / 3.0) / 3.0) + 3));
                List<int> xs3 = new List<int>();
                xs3.Add(xSmall);
                if (xHigh != xSmall && CheckCosetsDisjoint(p, beta, xHigh))
                {
                    xs3.Add(xHigh);
                }

                for (int xi = 0; xi < xs3.Count; xi++)
                {
                    int X = xs3[xi];
                    AppendSurjectivityRowM3(sb, p, groupOrder, beta, X, affPts.Count, yByX);
                }

                // For smaller primes, also evaluate m = 5 via meet-in-the-middle sum counting.
                if (p <= 127)
                {
                    int x5 = Math.Min(xMaxDisjoint, 6);
                    if (x5 >= 4)
                    {
                        AppendSurjectivityRowM5(sb, p, groupOrder, beta, x5, affPts.Count, yByX);
                    }
                }
            }

            File.WriteAllText(csvPath, sb.ToString(), new UTF8Encoding(false));
            Console.WriteLine("Wrote " + csvPath);
        }

        private static List<CosetElem> BuildFactorBase(int p, int beta, int X, bool mixed, Dictionary<int, int[]> yByX, out int xCoordCount, out int pointCount)
        {
            int beta2 = ModPos((long)beta * beta, p);
            int maxK = mixed ? 3 : 1;
            List<CosetElem> elems = new List<CosetElem>();
            xCoordCount = 0;
            pointCount = 0;
            for (int k = 0; k < maxK; k++)
            {
                int mul = (k == 0) ? 1 : (k == 1 ? beta : beta2);
                for (int x = 1; x < X; x++)
                {
                    int cx = ModPos((long)mul * x, p);
                    xCoordCount++;
                    int[] ys;
                    if (yByX.TryGetValue(cx, out ys))
                    {
                        pointCount += ys.Length;
                        elems.Add(new CosetElem(k, x, cx, ys));
                    }
                }
            }
            return elems;
        }

        private static void CountTupleSumsM3(int p, List<CosetElem> elems, out Dictionary<TupleKey, long> counts)
        {
            counts = new Dictionary<TupleKey, long>();
            int n = elems.Count;
            for (int i = 0; i < n; i++)
            {
                CosetElem e1 = elems[i];
                for (int a = 0; a < e1.Ys.Length; a++)
                {
                    AffinePoint p1 = new AffinePoint(e1.CanonicalX, e1.Ys[a], false);
                    for (int j = i + 1; j < n; j++)
                    {
                        CosetElem e2 = elems[j];
                        for (int b = 0; b < e2.Ys.Length; b++)
                        {
                            AffinePoint p12 = EcAdd(p1, new AffinePoint(e2.CanonicalX, e2.Ys[b], false), p);
                            for (int l = j + 1; l < n; l++)
                            {
                                CosetElem e3 = elems[l];
                                for (int c = 0; c < e3.Ys.Length; c++)
                                {
                                    AffinePoint sum = EcAdd(p12, new AffinePoint(e3.CanonicalX, e3.Ys[c], false), p);
                                    if (!sum.IsInfinity)
                                    {
                                        TupleKey key = new TupleKey(sum.X, sum.Y);
                                        long cur;
                                        counts.TryGetValue(key, out cur);
                                        counts[key] = cur + 1;
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        private static void CountTupleSumsM5(int p, List<CosetElem> elems, out Dictionary<TupleKey, long> counts)
        {
            counts = new Dictionary<TupleKey, long>();
            int n = elems.Count;
            // Exact ordered 5-tuple sum via pair-split (i < j < splitIdx) + triple-sum (splitIdx <= a < b < c):
            // Sum over pivot splitIdx = elems[j], specifically group by middle index cMid = index 2 of the 5-tuple:
            // Left pairs (i < j < cMid), mid (cMid), right pairs (cMid < u < v).
            // Time: O(n^3) sum table build + exact accumulation, negligible for n <= 20!
            for (int mid = 2; mid < n - 2; mid++)
            {
                Dictionary<TupleKey, long> left = new Dictionary<TupleKey, long>();
                long leftInf = 0;
                for (int i = 0; i < mid; i++)
                {
                    CosetElem ei = elems[i];
                    for (int a = 0; a < ei.Ys.Length; a++)
                    {
                        AffinePoint pi = new AffinePoint(ei.CanonicalX, ei.Ys[a], false);
                        for (int j = i + 1; j < mid; j++)
                        {
                            CosetElem ej = elems[j];
                            for (int b = 0; b < ej.Ys.Length; b++)
                            {
                                AffinePoint s = EcAdd(pi, new AffinePoint(ej.CanonicalX, ej.Ys[b], false), p);
                                if (s.IsInfinity)
                                {
                                    leftInf++;
                                }
                                else
                                {
                                    TupleKey key = new TupleKey(s.X, s.Y);
                                    long cur;
                                    left.TryGetValue(key, out cur);
                                    left[key] = cur + 1;
                                }
                            }
                        }
                    }
                }

                Dictionary<TupleKey, long> right = new Dictionary<TupleKey, long>();
                long rightInf = 0;
                for (int u = mid + 1; u < n; u++)
                {
                    CosetElem eu = elems[u];
                    for (int a = 0; a < eu.Ys.Length; a++)
                    {
                        AffinePoint pu = new AffinePoint(eu.CanonicalX, eu.Ys[a], false);
                        for (int v = u + 1; v < n; v++)
                        {
                            CosetElem ev = elems[v];
                            for (int b = 0; b < ev.Ys.Length; b++)
                            {
                                AffinePoint s = EcAdd(pu, new AffinePoint(ev.CanonicalX, ev.Ys[b], false), p);
                                if (s.IsInfinity)
                                {
                                    rightInf++;
                                }
                                else
                                {
                                    TupleKey key = new TupleKey(s.X, s.Y);
                                    long cur;
                                    right.TryGetValue(key, out cur);
                                    right[key] = cur + 1;
                                }
                            }
                        }
                    }
                }

                CosetElem em = elems[mid];
                for (int c = 0; c < em.Ys.Length; c++)
                {
                    AffinePoint pm = new AffinePoint(em.CanonicalX, em.Ys[c], false);
                    // Build left + pm sums:
                    List<KeyValuePair<AffinePoint, long>> leftPlusM = new List<KeyValuePair<AffinePoint, long>>(left.Count + 1);
                    if (leftInf > 0)
                    {
                        leftPlusM.Add(new KeyValuePair<AffinePoint, long>(pm, leftInf));
                    }
                    foreach (KeyValuePair<TupleKey, long> kv in left)
                    {
                        AffinePoint sumLM = EcAdd(new AffinePoint(kv.Key.X, kv.Key.Y, false), pm, p);
                        leftPlusM.Add(new KeyValuePair<AffinePoint, long>(sumLM, kv.Value));
                    }

                    for (int li = 0; li < leftPlusM.Count; li++)
                    {
                        AffinePoint pLM = leftPlusM[li].Key;
                        long wL = leftPlusM[li].Value;
                        if (rightInf > 0 && !pLM.IsInfinity)
                        {
                            TupleKey key = new TupleKey(pLM.X, pLM.Y);
                            long cur;
                            counts.TryGetValue(key, out cur);
                            counts[key] = cur + wL * rightInf;
                        }
                        foreach (KeyValuePair<TupleKey, long> rv in right)
                        {
                            AffinePoint pR = new AffinePoint(rv.Key.X, rv.Key.Y, false);
                            AffinePoint tot = EcAdd(pLM, pR, p);
                            if (!tot.IsInfinity)
                            {
                                TupleKey key = new TupleKey(tot.X, tot.Y);
                                long cur;
                                counts.TryGetValue(key, out cur);
                                counts[key] = cur + wL * rv.Value;
                            }
                        }
                    }
                }
            }
        }

        private static void AppendSurjectivityRowM3(
            StringBuilder sb, int p, int groupOrder, int beta, int X, int nAffine, Dictionary<int, int[]> yByX)
        {
            bool disjoint = CheckCosetsDisjoint(p, beta, X);
            if (!disjoint) throw new InvalidOperationException("Non-disjoint cosets requested for surjectivity test.");

            int ordXCoords, ordPts;
            List<CosetElem> ordElems = BuildFactorBase(p, beta, X, false, yByX, out ordXCoords, out ordPts);
            Dictionary<TupleKey, long> ordCounts;
            CountTupleSumsM3(p, ordElems, out ordCounts);

            int mixXCoords, mixPts;
            List<CosetElem> mixElems = BuildFactorBase(p, beta, X, true, yByX, out mixXCoords, out mixPts);
            Dictionary<TupleKey, long> mixCounts;
            CountTupleSumsM3(p, mixElems, out mixCounts);

            FormatSurjectivityRow(sb, p, groupOrder, beta, 3, X, disjoint,
                ordXCoords, mixXCoords, ordPts, mixPts, nAffine, ordCounts, mixCounts);
        }

        private static void AppendSurjectivityRowM5(
            StringBuilder sb, int p, int groupOrder, int beta, int X, int nAffine, Dictionary<int, int[]> yByX)
        {
            bool disjoint = CheckCosetsDisjoint(p, beta, X);
            if (!disjoint) throw new InvalidOperationException("Non-disjoint cosets requested for m=5.");

            int ordXCoords, ordPts;
            List<CosetElem> ordElems = BuildFactorBase(p, beta, X, false, yByX, out ordXCoords, out ordPts);
            Dictionary<TupleKey, long> ordCounts;
            CountTupleSumsM5(p, ordElems, out ordCounts);

            int mixXCoords, mixPts;
            List<CosetElem> mixElems = BuildFactorBase(p, beta, X, true, yByX, out mixXCoords, out mixPts);
            Dictionary<TupleKey, long> mixCounts;
            CountTupleSumsM5(p, mixElems, out mixCounts);

            FormatSurjectivityRow(sb, p, groupOrder, beta, 5, X, disjoint,
                ordXCoords, mixXCoords, ordPts, mixPts, nAffine, ordCounts, mixCounts);
        }

        private static void FormatSurjectivityRow(
            StringBuilder sb, int p, int groupOrder, int beta, int m, int X, bool disjoint,
            int ordXCoords, int mixXCoords, int ordPts, int mixPts, int nAffine,
            Dictionary<TupleKey, long> ordCounts, Dictionary<TupleKey, long> mixCounts)
        {
            int ordCov = ordCounts.Count;
            long ordTot = 0;
            foreach (KeyValuePair<TupleKey, long> kv in ordCounts) ordTot += kv.Value;

            int mixCov = mixCounts.Count;
            long mixTot = 0;
            foreach (KeyValuePair<TupleKey, long> kv in mixCounts) mixTot += kv.Value;

            double ordFrac = (double)ordCov / nAffine;
            double mixFrac = (double)mixCov / nAffine;
            double ordMult = (double)ordTot / nAffine;
            double mixMult = (double)mixTot / nAffine;
            string gainStr = ordCov > 0
                ? ((double)mixCov / ordCov).ToString("F2", CultureInfo.InvariantCulture)
                : "NA";

            sb.AppendLine(string.Format(CultureInfo.InvariantCulture,
                "{0},{1},{2},{3},{4},{5},{6},{7},{8},{9},{10},{11:F4},{12:F4},{13},{14:F4},{15:F4},{16}",
                p, groupOrder, beta, m, X, disjoint ? 1 : 0,
                ordXCoords, mixXCoords, ordPts, mixPts,
                ordCov, ordFrac, ordMult,
                mixCov, mixFrac, mixMult, gainStr));
        }

        // =====================================================================
        // Experiment 2: Exact DPLL / Backtracking QRR-RNS #SAT vs E(F_p)
        // =====================================================================
        private static void RunDpllExactCountExperiment(string csvPath)
        {
            SplitMix64 rng = new SplitMix64(BENCH_SEED);
            int[] primes = new int[] { 43, 67, 79, 103, 127 };
            StringBuilder sb = new StringBuilder();
            sb.AppendLine("mode,p,m,X,xR,yR,exact_ec_count,qrr_rns_count,discrepancy,nodes_visited,elapsed_ms");

            for (int pi = 0; pi < primes.Length; pi++)
            {
                int p = primes[pi];
                Dictionary<int, int[]> yByX;
                List<AffinePoint> affPts = EnumerateCurvePoints(p, out yByX);
                int beta = FindCanonicalBeta(p);

                // Choose X where cosets F_0, F_1, F_2 are disjoint AND (X - 1)^3 < 5 * p.
                int X = 2;
                for (int cand = 3; cand <= 10 && cand < p; cand++)
                {
                    long cube = (long)(cand - 1) * (cand - 1) * (cand - 1);
                    if (CheckCosetsDisjoint(p, beta, cand) && cube < 5L * p)
                    {
                        X = cand;
                    }
                }

                // Collect canonical non-factor-base (outside all 3 cosets!) targets.
                HashSet<int> forbiddenX = new HashSet<int>();
                int beta2 = ModPos((long)beta * beta, p);
                for (int x = 1; x < X; x++)
                {
                    forbiddenX.Add(x);
                    forbiddenX.Add(ModPos((long)beta * x, p));
                    forbiddenX.Add(ModPos((long)beta2 * x, p));
                }

                List<AffinePoint> eligibleTargets = new List<AffinePoint>();
                for (int i = 0; i < affPts.Count; i++)
                {
                    if (!forbiddenX.Contains(affPts[i].X))
                    {
                        eligibleTargets.Add(affPts[i]);
                    }
                }

                // Compute exact EC ordered relation counts for ordinary and mixed_glv.
                int dummy1, dummy2;
                List<CosetElem> ordElems = BuildFactorBase(p, beta, X, false, yByX, out dummy1, out dummy2);
                Dictionary<TupleKey, long> ordEcCounts;
                CountTupleSumsM3(p, ordElems, out ordEcCounts);

                List<CosetElem> mixElems = BuildFactorBase(p, beta, X, true, yByX, out dummy1, out dummy2);
                Dictionary<TupleKey, long> mixEcCounts;
                CountTupleSumsM3(p, mixElems, out mixEcCounts);

                // Select deterministic targets (including p=43, R=(17, 12) from paper).
                List<AffinePoint> targets = new List<AffinePoint>();
                if (p == 43 && !forbiddenX.Contains(17))
                {
                    targets.Add(new AffinePoint(17, 12, false));
                }

                // Pick one target with positive ordinary count (if any) and one positive mixed count, plus random draw.
                List<AffinePoint> posOrd = new List<AffinePoint>();
                List<AffinePoint> posMix = new List<AffinePoint>();
                for (int i = 0; i < eligibleTargets.Count; i++)
                {
                    AffinePoint pt = eligibleTargets[i];
                    TupleKey k = new TupleKey(pt.X, pt.Y);
                    if (ordEcCounts.ContainsKey(k)) posOrd.Add(pt);
                    if (mixEcCounts.ContainsKey(k)) posMix.Add(pt);
                }
                if (posOrd.Count > 0)
                {
                    AffinePoint picked = posOrd[rng.NextInt(posOrd.Count)];
                    if (!ContainsPoint(targets, picked)) targets.Add(picked);
                }
                if (posMix.Count > 0)
                {
                    AffinePoint picked = posMix[rng.NextInt(posMix.Count)];
                    if (!ContainsPoint(targets, picked)) targets.Add(picked);
                }
                while (targets.Count < 3 && eligibleTargets.Count > 0)
                {
                    AffinePoint picked = eligibleTargets[rng.NextInt(eligibleTargets.Count)];
                    if (!ContainsPoint(targets, picked)) targets.Add(picked);
                }

                // Small pairwise coprime RNS primes > p with product > 2 * B_max * p^2 (B_max = 12).
                int[] rnsModuli = ChooseCoprimeRnsModuli(p, 12);

                for (int ti = 0; ti < targets.Count; ti++)
                {
                    AffinePoint R = targets[ti];
                    TupleKey key = new TupleKey(R.X, R.Y);

                    long ecOrd = 0;
                    ordEcCounts.TryGetValue(key, out ecOrd);
                    DpllResult rnsOrd = SolveQrrRnsDpll(p, beta, X, R, false, rnsModuli, 12);
                    long discOrd = Math.Abs(ecOrd - rnsOrd.Count);
                    if (discOrd != 0)
                    {
                        throw new InvalidOperationException(string.Format(CultureInfo.InvariantCulture,
                            "Discrepancy (ordinary) p={0} R=({1},{2}): ec={3}, rns={4}", p, R.X, R.Y, ecOrd, rnsOrd.Count));
                    }
                    sb.AppendLine(string.Format(CultureInfo.InvariantCulture,
                        "ordinary,{0},{1},{2},{3},{4},{5},{6},{7},{8},{9:F3}",
                        p, 3, X, R.X, R.Y, ecOrd, rnsOrd.Count, discOrd, rnsOrd.NodesVisited, rnsOrd.ElapsedMs));

                    long ecMix = 0;
                    mixEcCounts.TryGetValue(key, out ecMix);
                    DpllResult rnsMix = SolveQrrRnsDpll(p, beta, X, R, true, rnsModuli, 12);
                    long discMix = Math.Abs(ecMix - rnsMix.Count);
                    if (discMix != 0)
                    {
                        throw new InvalidOperationException(string.Format(CultureInfo.InvariantCulture,
                            "Discrepancy (mixed_glv) p={0} R=({1},{2}): ec={3}, rns={4}", p, R.X, R.Y, ecMix, rnsMix.Count));
                    }
                    sb.AppendLine(string.Format(CultureInfo.InvariantCulture,
                        "mixed_glv,{0},{1},{2},{3},{4},{5},{6},{7},{8},{9:F3}",
                        p, 3, X, R.X, R.Y, ecMix, rnsMix.Count, discMix, rnsMix.NodesVisited, rnsMix.ElapsedMs));
                }
            }

            File.WriteAllText(csvPath, sb.ToString(), new UTF8Encoding(false));
            Console.WriteLine("Wrote " + csvPath);
        }

        private static bool ContainsPoint(List<AffinePoint> list, AffinePoint p)
        {
            for (int i = 0; i < list.Count; i++)
            {
                if (list[i].X == p.X && list[i].Y == p.Y) return true;
            }
            return false;
        }

        private static bool IsPrime(int n)
        {
            if (n < 2) return false;
            if (n % 2 == 0) return n == 2;
            for (int d = 3; d * d <= n; d += 2)
            {
                if (n % d == 0) return false;
            }
            return true;
        }

        private static int[] ChooseCoprimeRnsModuli(int p, int bMax)
        {
            BigInteger target = (BigInteger)2 * bMax * p * p;
            BigInteger prod = BigInteger.One;
            List<int> mods = new List<int>();
            int cand = Math.Max(131, p + 2);
            if ((cand & 1) == 0) cand++;
            while (prod <= target)
            {
                if (cand != p && IsPrime(cand))
                {
                    mods.Add(cand);
                    prod *= cand;
                }
                cand += 2;
            }
            return mods.ToArray();
        }

        private static long SolveFromRnsCrt(long[] residues, int[] moduli, BigInteger M, long[] crtCoeff, long bMaxP)
        {
            // Recover unique integer q in (-M/2, M/2] such that q === residues[j] (mod moduli[j]).
            BigInteger sum = BigInteger.Zero;
            for (int j = 0; j < moduli.Length; j++)
            {
                sum += (BigInteger)residues[j] * crtCoeff[j];
            }
            sum %= M;
            if (sum < 0) sum += M;
            if (sum * 2 > M) sum -= M;
            long q = (long)sum;
            if (Math.Abs(q) >= bMaxP)
            {
                return long.MinValue;
            }
            return q;
        }

        private static DpllResult SolveQrrRnsDpll(
            int p, int beta, int X, AffinePoint R, bool mixed, int[] rnsModuli, int bMax)
        {
            Stopwatch sw = Stopwatch.StartNew();
            int t = rnsModuli.Length;
            BigInteger M = BigInteger.One;
            for (int j = 0; j < t; j++) M *= rnsModuli[j];

            long[] crtCoeff = new long[t];
            long[] pInvMod = new long[t];
            long[] negTwoInvMod = new long[t];
            for (int j = 0; j < t; j++)
            {
                int mj = rnsModuli[j];
                BigInteger mjOther = M / mj;
                int inv = ModInv((int)(mjOther % mj), mj);
                crtCoeff[j] = (long)((mjOther * inv) % M);
                pInvMod[j] = ModInv(p % mj, mj);
                negTwoInvMod[j] = ModInv(mj - 2, mj);
            }

            long bMaxP = (long)bMax * p;
            long xR = R.X;
            long yR = R.Y;
            long xR2 = ModPos((long)R.X * R.X, p);
            long beta1 = mixed ? beta : 1;
            long beta2 = mixed ? ModPos((long)beta * beta, p) : 1;
            long xR_b1 = mixed ? ModPos(xR * beta1, p) : xR;
            long xR_b2 = mixed ? ModPos(xR * beta2, p) : xR;

            int maxK = mixed ? 3 : 1;
            List<int> kos = new List<int>();
            List<int> xos = new List<int>();
            for (int k = 0; k < maxK; k++)
            {
                for (int x = 1; x < X; x++)
                {
                    kos.Add(k);
                    xos.Add(x);
                }
            }

            int totalElems = kos.Count;
            long count = 0;
            long nodes = 0;
            long[] resBuf = new long[t];

            for (int i0 = 0; i0 < totalElems; i0++)
            {
                int k0 = kos[i0], x0 = xos[i0];
                Cyclo3 u0 = (k0 == 0) ? new Cyclo3(x0, 0, 0) : (k0 == 1 ? new Cyclo3(0, x0, 0) : new Cyclo3(0, 0, x0));
                for (int i1 = i0 + 1; i1 < totalElems; i1++)
                {
                    int k1 = kos[i1], x1 = xos[i1];
                    Cyclo3 u1 = (k1 == 0) ? new Cyclo3(x1, 0, 0) : (k1 == 1 ? new Cyclo3(0, x1, 0) : new Cyclo3(0, 0, x1));
                    Cyclo3 s01 = Cyclo3.Add(u0, u1);
                    Cyclo3 p01 = Cyclo3.Mul(u0, u1);

                    for (int i2 = i1 + 1; i2 < totalElems; i2++)
                    {
                        nodes++;
                        int k2 = kos[i2], x2 = xos[i2];
                        Cyclo3 u2 = (k2 == 0) ? new Cyclo3(x2, 0, 0) : (k2 == 1 ? new Cyclo3(0, x2, 0) : new Cyclo3(0, 0, x2));
                        Cyclo3 e1 = Cyclo3.Add(s01, u2);
                        Cyclo3 e2 = Cyclo3.Add(p01, Cyclo3.Mul(s01, u2));
                        Cyclo3 e3 = Cyclo3.Mul(p01, u2);

                        long evE1 = e1.C0 + beta1 * e1.C1 + beta2 * e1.C2;
                        long evE2 = e2.C0 + beta1 * e2.C1 + beta2 * e2.C2;
                        long evE3 = e3.C0 + beta1 * e3.C1 + beta2 * e3.C2;
                        long evXrE1 = xR * e1.C0 + xR_b1 * e1.C1 + xR_b2 * e1.C2;
                        long evXrE2 = xR * e2.C0 + xR_b1 * e2.C1 + xR_b2 * e2.C2;
                        long evXrE3 = xR * e3.C0 + xR_b1 * e3.C1 + xR_b2 * e3.C2;

                        // Branch on c2 in [0, p-1].
                        // Unit propagation on L_3 = 2*c1 - c2^2 + evE1 + xR = q3*p:
                        // since 0 <= 2*c1 < 2*p, only quotients q3 near floor((c2^2 - evE1 - xR) / p) can yield 0 <= c1 < p.
                        long e1PlusXr = evE1 + xR;
                        for (long c2 = 0; c2 < p; c2++)
                        {
                            long baseL3 = e1PlusXr - c2 * c2;
                            long qMin = (long)Math.Floor((double)baseL3 / p) - 1;
                            long qMax = (long)Math.Ceiling((double)(2L * (p - 1) + baseL3) / p) + 1;
                            for (long q3 = qMin; q3 <= qMax; q3++)
                            {
                                nodes++;
                                if (Math.Abs(q3) >= bMaxP) continue;
                                long num2c1 = q3 * p - baseL3;
                                if (num2c1 < 0 || (num2c1 & 1L) != 0) continue;
                                long c1 = num2c1 >> 1;
                                if (c1 >= p) continue;

                                // Verify L_3 === q3 * p (mod m_j) for every RNS modulus m_j!
                                long l3Int = 2L * c1 + baseL3;
                                bool okL3 = true;
                                for (int j = 0; j < t; j++)
                                {
                                    int mj = rnsModuli[j];
                                    if (ModPosL(l3Int - q3 * p, mj) != 0)
                                    {
                                        okL3 = false;
                                        break;
                                    }
                                }
                                if (!okL3) continue;

                                // Unit propagation on L_R = c0 + xR*c1 - yR*c2 + xR2 = qR*p:
                                long offsetLR = xR * c1 - yR * c2 + xR2;
                                long qRMin = (long)Math.Floor((double)offsetLR / p) - 1;
                                long qRMax = (long)Math.Ceiling((double)(offsetLR + p - 1) / p) + 1;
                                for (long qR = qRMin; qR <= qRMax; qR++)
                                {
                                    long c0 = qR * p - offsetLR;
                                    if (c0 < 0 || c0 >= p) continue;
                                    if (Math.Abs(qR) >= bMaxP) continue;

                                    long[] lVals = new long[]
                                    {
                                        c0 + offsetLR,
                                        l3Int,
                                        c1 * c1 + 2L * c0 - evE2 - evXrE1,
                                        2L * c1 * c0 + evE3 + evXrE2,
                                        c0 * c0 - 7L * c2 * c2 - evXrE3
                                    };

                                    bool allRnsOk = true;
                                    for (int eq = 0; eq < 5; eq++)
                                    {
                                        long lk = lVals[eq];
                                        for (int j = 0; j < t; j++)
                                        {
                                            int mj = rnsModuli[j];
                                            resBuf[j] = ModPosL(ModPosL(lk, mj) * pInvMod[j], mj);
                                        }
                                        long qRec = SolveFromRnsCrt(resBuf, rnsModuli, M, crtCoeff, bMaxP);
                                        if (qRec == long.MinValue)
                                        {
                                            allRnsOk = false;
                                            break;
                                        }
                                        // Check shifted quotient and all RNS congruences directly:
                                        long qShift = qRec + bMaxP;
                                        if (qShift < 0 || qShift >= 2L * bMaxP)
                                        {
                                            allRnsOk = false;
                                            break;
                                        }
                                        for (int j = 0; j < t; j++)
                                        {
                                            int mj = rnsModuli[j];
                                            long lhs = ModPosL(lk, mj);
                                            long rhs = ModPosL((qShift - bMaxP) * p, mj);
                                            if (lhs != rhs)
                                            {
                                                allRnsOk = false;
                                                break;
                                            }
                                        }
                                        if (!allRnsOk) break;
                                    }

                                    if (allRnsOk)
                                    {
                                        count++;
                                    }
                                }
                            }
                        }
                    }
                }
            }

            sw.Stop();
            return new DpllResult(count, nodes, sw.Elapsed.TotalMilliseconds);
        }

        // =====================================================================
        // Experiment 3: Secp256k1 Formula Cross-Check & Scaled Surrogate Witness Graph
        // =====================================================================
        private static void RunGateAndTreewidthExperiment(string csvPath)
        {
            StringBuilder sb = new StringBuilder();
            sb.AppendLine("kind,m,b_bits,r_bits,rns_moduli,word_bits,witness_bits,rns_muls_per_mod,rns_gates_per_mod,total_dag_gates,total_checks,deg3_edges,max_degree,max_table_size,func_ec_schoolbook_gates,func_ec_schoolbook_ratio,func_ec_karatsuba2_model_gates,func_ec_karatsuba2_ratio,rel_ec_schoolbook_gates,rel_ec_schoolbook_ratio,primal_vertices,primal_edges,tw_minfill,tw_mmd_lb,crt_cut_bits,tw_minfill_over_b,tw_mmd_over_b");

            // Part A: Numerically cross-check the closed-form gate, check, edge, and cost-model
            // ratio formulas from QRR/GateBTN.lean (for ordinary single-coset QRR circuits),
            // rather than constructing or simulating the full 6.56M-20.02M-gate circuits in C#.
            int[] ms = new int[] { 3, 5, 7 };
            int[] rs = new int[] { 86, 52, 37 };
            long[] rnsMuls = new long[] { 17L, 35L, 59L };
            long[] rnsGates = new long[] { 542508L, 1120334L, 1893050L };
            long[] totalGates = new long[] { 6558503L, 12336769L, 20024776L };
            long[] totalChecks = new long[] { 56L, 80L, 104L };
            long[] deg3Edges = new long[] { 45912027L, 86360999L, 140178155L };
            long schoolbook256 = 6L * 256L * 256L; // 393,216
            long karatsuba2Lb = 9L * (6L * 64L * 64L); // 221,184

            for (int i = 0; i < 3; i++)
            {
                int m = ms[i];
                int r = rs[i];
                long wBits = (long)m * r + (long)m * 256L + (long)(m + 2) * 262L;
                long expectedGates =
                    (r - 1) + (long)(m - 1) * (6L * r + 1) + (long)m * 1537L + (long)(m + 2) * 1573L +
                    9L * ((long)m * (r <= 63 ? 0L : 5772L) + (long)m * 17316L + (long)(m + 2) * 23088L + rnsGates[i]);
                long expectedChecks = m + m + (m + 2) + 9L * (m + 2);
                long expectedEdges = 2L + wBits + 7L * expectedGates + 3L * expectedChecks;

                if (expectedGates != totalGates[i] || expectedChecks != totalChecks[i] || expectedEdges != deg3Edges[i])
                {
                    throw new InvalidOperationException("Lean secp256k1 gate/edge formula mismatch at m=" + m);
                }

                long funcEcMuls = 255L * m + 12L * (m - 1) + 2L;
                long relEcMuls = 3L * m + 12L * (m - 1) + 2L;
                long funcSbGates = funcEcMuls * schoolbook256;
                long funcKbGates = funcEcMuls * karatsuba2Lb;
                long relSbGates = relEcMuls * schoolbook256;

                double sbSpeed = (double)funcSbGates / totalGates[i];
                double kbSpeed = (double)funcKbGates / totalGates[i];
                double relSpeed = (double)relSbGates / totalGates[i];

                sb.AppendLine(string.Format(CultureInfo.InvariantCulture,
                    "secp256k1_lean_formula_crosscheck,{0},256,{1},9,64,{2},{3},{4},{5},{6},{7},3,8,{8},{9:F2},{10},{11:F2},{12},{13:F2},0,0,0,0,0,0.000,0.000",
                    m, r, wBits, rnsMuls[i], rnsGates[i], totalGates[i], totalChecks[i], deg3Edges[i],
                    funcSbGates, sbSpeed, funcKbGates, kbSpeed, relSbGates, relSpeed));
            }

            // Part B: Empirical observations on a synthetic surrogate witness graph across six finite
            // bit-widths (b in {8, 12, 16, 20, 24, 32}, m = 3) using PRNG-shifted residue-lane
            // couplings -- NOT the exact incidence graph of qrrDeg3BTN_m and NOT a proven
            // asymptotic lower bound for the actual Lean-verified BTN.
            int[] bitWidths = new int[] { 8, 12, 16, 20, 24, 32 };
            SplitMix64 rng = new SplitMix64(BENCH_SEED ^ 0x55AA33CCUL);

            for (int bi = 0; bi < bitWidths.Length; bi++)
            {
                int b = bitWidths[bi];
                int r = (b + 2) / 3;
                int bq = b + 5;
                int w = (b <= 12) ? 8 : (b <= 24 ? 12 : 16);
                int tMods = (2 * b + 5 + w - 1) / w;
                int nWitness = 3 * r + 3 * b + 5 * bq;

                HashSet<int>[] adj = BuildScaledQrrRnsPrimalGraph(b, r, bq, w, tMods, rng);
                long edgeCount = CountEdges(adj);
                int twMinFill = ComputeMinFillTreewidth(adj);
                int twMmdLb = ComputeMmdPlusLowerBound(adj);
                int crtCut = ComputeBalancedWitnessCrtCut(adj, nWitness);

                sb.AppendLine(string.Format(CultureInfo.InvariantCulture,
                    "scaled_surrogate_treewidth,3,{0},{1},{2},{3},{4},0,0,0,0,0,3,8,0,0.00,0,0.00,0,0.00,{4},{5},{6},{7},{8},{9:F3},{10:F3}",
                    b, r, tMods, w, nWitness, edgeCount, twMinFill, twMmdLb, crtCut,
                    (double)twMinFill / b, (double)twMmdLb / b));
            }

            File.WriteAllText(csvPath, sb.ToString(), new UTF8Encoding(false));
            Console.WriteLine("Wrote " + csvPath);
        }

        private static void AddUndirectedEdge(HashSet<int>[] adj, int u, int v)
        {
            if (u == v) return;
            adj[u].Add(v);
            adj[v].Add(u);
        }

        private static HashSet<int>[] BuildScaledQrrRnsPrimalGraph(int b, int r, int bq, int w, int tMods, SplitMix64 rng)
        {
            // Witness bits:
            // x[0..2]: 3 * r bits
            // c[0..2]: 3 * b bits
            // q'[0..4]: 5 * bq bits
            int xOff = 0;
            int cOff = 3 * r;
            int qOff = cOff + 3 * b;
            int n = qOff + 5 * bq;

            HashSet<int>[] adj = new HashSet<int>[n];
            for (int i = 0; i < n; i++) adj[i] = new HashSet<int>();

            // 1. Strict ordering 0 < x0 < x1 < x2 < 2^r (ripple comparator bit couplings):
            for (int i = 0; i < 2; i++)
            {
                for (int bit = 0; bit < r; bit++)
                {
                    int u = xOff + i * r + bit;
                    int v = xOff + (i + 1) * r + bit;
                    AddUndirectedEdge(adj, u, v);
                    if (bit + 1 < r)
                    {
                        AddUndirectedEdge(adj, u, xOff + i * r + bit + 1);
                        AddUndirectedEdge(adj, v, xOff + (i + 1) * r + bit + 1);
                        AddUndirectedEdge(adj, u, xOff + (i + 1) * r + bit + 1);
                    }
                }
            }

            // 2. Range check carry chains on c[0..2] < p and q'[0..4] < 2Bp:
            for (int i = 0; i < 3; i++)
            {
                for (int bit = 0; bit + 1 < b; bit++)
                {
                    AddUndirectedEdge(adj, cOff + i * b + bit, cOff + i * b + bit + 1);
                }
            }
            for (int k = 0; k < 5; k++)
            {
                for (int bit = 0; bit + 1 < bq; bit++)
                {
                    AddUndirectedEdge(adj, qOff + k * bq + bit, qOff + k * bq + bit + 1);
                }
            }

            // 3. Synthetic surrogate residue-lane couplings across tMods simulated word lanes:
            // This constructs a surrogate witness graph (with deterministic PRNG-shifted lane offsets)
            // rather than extracting the exact incidence graph of the Lean-verified qrrDeg3BTN_m circuit.
            for (int j = 0; j < tMods; j++)
            {
                int shiftA = (int)(rng.NextU64() % (ulong)w);
                int shiftB = (int)(rng.NextU64() % (ulong)w);
                for (int pos = 0; pos < w; pos++)
                {
                    // Collect bit representatives colliding at residue lane `pos` mod m_j:
                    int posA = (pos + shiftA) % w;
                    int posB = (pos + shiftB) % w;

                    // L_R: couples c0[pos], c1[posA], c2[posB], q'[0, pos]:
                    for (int bit = pos; bit < b; bit += w)
                    {
                        int qBit = Math.Min(bit, bq - 1);
                        AddUndirectedEdge(adj, cOff + bit, qOff + qBit);
                    }
                    for (int bit = posA; bit < b; bit += w)
                    {
                        int qBit = pos % Math.Min(w, bq);
                        AddUndirectedEdge(adj, cOff + b + bit, qOff + qBit);
                    }
                    for (int bit = posB; bit < b; bit += w)
                    {
                        int qBit = pos % Math.Min(w, bq);
                        AddUndirectedEdge(adj, cOff + 2 * b + bit, qOff + qBit);
                    }

                    // L_3..L_0: couple x_i, c_i, q'[1..4] along shifted residue lanes (x * x and c * c):
                    for (int bx = pos % r; bx < r; bx += w)
                    {
                        AddUndirectedEdge(adj, xOff + bx, qOff + 1 * bq + (pos % bq));
                        AddUndirectedEdge(adj, xOff + r + bx, qOff + 2 * bq + (pos % bq));
                        AddUndirectedEdge(adj, xOff + 2 * r + bx, qOff + 3 * bq + (pos % bq));
                        AddUndirectedEdge(adj, xOff + bx, cOff + (pos % b));
                    }
                    for (int bc = pos; bc < b; bc += w)
                    {
                        AddUndirectedEdge(adj, cOff + bc, qOff + 4 * bq + (bc % bq));
                        AddUndirectedEdge(adj, cOff + b + bc, qOff + 3 * bq + (bc % bq));
                        AddUndirectedEdge(adj, cOff + 2 * b + bc, qOff + 2 * bq + (bc % bq));
                        AddUndirectedEdge(adj, cOff + bc, cOff + b + (posA % b));
                        AddUndirectedEdge(adj, cOff + b + bc, cOff + 2 * b + (posB % b));
                    }
                }
            }

            return adj;
        }

        private static long CountEdges(HashSet<int>[] adj)
        {
            long sum = 0;
            for (int i = 0; i < adj.Length; i++) sum += adj[i].Count;
            return sum / 2;
        }

        private static int ComputeMinFillTreewidth(HashSet<int>[] orig)
        {
            int n = orig.Length;
            HashSet<int>[] g = new HashSet<int>[n];
            bool[] alive = new bool[n];
            for (int i = 0; i < n; i++)
            {
                g[i] = new HashSet<int>(orig[i]);
                alive[i] = true;
            }

            int width = 0;
            for (int step = 0; step < n; step++)
            {
                int bestV = -1;
                long bestFill = long.MaxValue;
                int bestDeg = int.MaxValue;

                for (int v = 0; v < n; v++)
                {
                    if (!alive[v]) continue;
                    int deg = g[v].Count;
                    if (deg <= 1)
                    {
                        bestV = v;
                        bestDeg = deg;
                        bestFill = 0;
                        break;
                    }

                    long fill = 0;
                    int[] nbrs = new int[deg];
                    g[v].CopyTo(nbrs);
                    for (int i = 0; i < deg; i++)
                    {
                        HashSet<int> ni = g[nbrs[i]];
                        for (int j = i + 1; j < deg; j++)
                        {
                            if (!ni.Contains(nbrs[j]))
                            {
                                fill++;
                                if (fill > bestFill) break;
                            }
                        }
                        if (fill > bestFill) break;
                    }

                    if (fill < bestFill || (fill == bestFill && deg < bestDeg))
                    {
                        bestFill = fill;
                        bestDeg = deg;
                        bestV = v;
                    }
                }

                if (bestDeg > width) width = bestDeg;
                alive[bestV] = false;
                int[] elimNbrs = new int[g[bestV].Count];
                g[bestV].CopyTo(elimNbrs);
                for (int i = 0; i < elimNbrs.Length; i++)
                {
                    g[elimNbrs[i]].Remove(bestV);
                }
                for (int i = 0; i < elimNbrs.Length; i++)
                {
                    int u = elimNbrs[i];
                    for (int j = i + 1; j < elimNbrs.Length; j++)
                    {
                        int v = elimNbrs[j];
                        g[u].Add(v);
                        g[v].Add(u);
                    }
                }
                g[bestV].Clear();
            }

            return width;
        }

        private static int ComputeMmdPlusLowerBound(HashSet<int>[] orig)
        {
            // MMD+ (least-common-neighbor tie-break): contracts min-degree vertex into a neighbor,
            // tracking max step minimum degree — a valid lower bound on exact treewidth tw(G).
            int n = orig.Length;
            HashSet<int>[] g = new HashSet<int>[n];
            bool[] alive = new bool[n];
            for (int i = 0; i < n; i++)
            {
                g[i] = new HashSet<int>(orig[i]);
                alive[i] = true;
            }

            int lb = 0;
            for (int rem = n; rem > 1; rem--)
            {
                int minV = -1;
                int minDeg = int.MaxValue;
                for (int v = 0; v < n; v++)
                {
                    if (!alive[v]) continue;
                    int d = g[v].Count;
                    if (d < minDeg)
                    {
                        minDeg = d;
                        minV = v;
                        if (minDeg == 0) break;
                    }
                }

                if (minDeg > lb) lb = minDeg;
                if (minDeg == 0)
                {
                    alive[minV] = false;
                    continue;
                }

                // Contract minV into neighbor u minimizing |N(minV) intersect N(u)|.
                int bestU = -1;
                int bestCommon = int.MaxValue;
                HashSet<int> nMin = g[minV];
                foreach (int u in nMin)
                {
                    int common = 0;
                    HashSet<int> nU = g[u];
                    foreach (int z in nMin)
                    {
                        if (z != u && nU.Contains(z)) common++;
                    }
                    if (common < bestCommon)
                    {
                        bestCommon = common;
                        bestU = u;
                    }
                }

                alive[minV] = false;
                foreach (int w in nMin)
                {
                    g[w].Remove(minV);
                    if (w != bestU)
                    {
                        g[w].Add(bestU);
                        g[bestU].Add(w);
                    }
                }
                g[minV].Clear();
            }

            return lb;
        }

        private static int ComputeBalancedWitnessCrtCut(HashSet<int>[] adj, int nWitness)
        {
            // Balanced bipartition of witness bits into low-half (0..nWitness/2-1) and high-half:
            // report the vertex boundary size across the cut (CRT information crossing between halves),
            // computed after 2-opt Fiduccia-Mattheyses refinement minimizing cut edges.
            int n = nWitness;
            bool[] side = new bool[n];
            int half = n / 2;
            for (int i = half; i < n; i++) side[i] = true;

            bool improved = true;
            int pass = 0;
            while (improved && pass < 20)
            {
                improved = false;
                pass++;
                for (int u = 0; u < n; u++)
                {
                    if (side[u]) continue;
                    int gainU = CutGain(adj, side, u);
                    int bestV = -1;
                    int bestPairGain = 0;
                    for (int v = 0; v < n; v++)
                    {
                        if (!side[v]) continue;
                        int gainV = CutGain(adj, side, v);
                        int both = adj[u].Contains(v) ? 2 : 0;
                        int pairGain = gainU + gainV - both;
                        if (pairGain > bestPairGain)
                        {
                            bestPairGain = pairGain;
                            bestV = v;
                        }
                    }
                    if (bestV >= 0)
                    {
                        side[u] = true;
                        side[bestV] = false;
                        improved = true;
                    }
                }
            }

            // Vertex separator size on left side across the balanced cut:
            HashSet<int> sep = new HashSet<int>();
            for (int u = 0; u < n; u++)
            {
                if (side[u]) continue;
                foreach (int v in adj[u])
                {
                    if (side[v])
                    {
                        sep.Add(u);
                        break;
                    }
                }
            }
            return sep.Count;
        }

        private static int CutGain(HashSet<int>[] adj, bool[] side, int u)
        {
            int ext = 0;
            int intr = 0;
            bool s = side[u];
            foreach (int v in adj[u])
            {
                if (side[v] == s) intr++;
                else ext++;
            }
            return ext - intr;
        }
    }
}
