# Periodic Tessellations of the Dominant Weyl Chamber by Horn Polytopes (MathOverflow 313075)

Complete, self-contained Lean 4 affirmative resolution of
[MathOverflow question 313075](https://mathoverflow.net/questions/313075) (*"Tiling with Horn's
polytopes"*, posed by Denis Serre on October 17, 2018), together with a standalone AMS LaTeX paper.

## Main Results

In the $(n - 1)$-dimensional trace-zero hyperplane
$H_n = \{x \in \mathbb{R}^n : \sum_i x_i = 0\}$ (`Mathoverflow313075.TraceZero n`), let
$P_n = \{x \in H_n : x_0 \le \cdots \le x_{n-1}\}$ (`Mathoverflow313075.chamber n`) denote the
closed dominant Weyl chamber, and for $a, b \in P_n$ let $Q(a, b)$
(`Mathoverflow313075.hornPolytope a b`) and $Q_{\mathbb{R}}(a, b)$
(`Mathoverflow313075.realHornPolytope a b`) denote the complex Hermitian and real symmetric Horn
polytopes of ordered spectra of sums $A + B$ with ordered spectra $a$ and $b$. Denis Serre asked
whether for every $n \ge 2$, $P_n$ admits a tessellation by Horn polytopes $Q(a, b)$, remarking that
periodic tilings appeared to be out of the question.

Let $\rho_n \in P_n$ (`Mathoverflow313075.weylVector n`) be the Weyl vector
$(\rho_n)_i = i - (n - 1)/2$, let $\Pi_{n-1}$ (`Mathoverflow313075.weylPermutohedron n`) be the
regular permutohedron cut out on $H_n$ by $\sum_{k \in K} x_k \ge -|K|(n - |K|)/2$, and let
$\omega_k$ (`Mathoverflow313075.fundamentalWeightVec n k`, $k \in \{0, \dots, n - 2\}$) be the
scaled fundamental weights spanning the dual root lattice $A_{n-1}^*$. Without invoking Horn's
conjecture, symplectic convexity, Schubert calculus, or Fulton's real-symmetric comparison theorem,
we prove:

1. **`Mathoverflow313075.realHornPolytope_weylVector`** &
   **`Mathoverflow313075.hornPolytope_weylVector`**: For every $n$ and every $a \in H_n$ with unit
   adjacent spectral gaps $a_{i+1} - a_i \ge 1$,
   $Q_{\mathbb{R}}(a, \rho_n) = Q(a, \rho_n) = \{c \in P_n : c - a \in \Pi_{n-1}\}$, established via
   a direct spectral-splitting proof of Lidskii's inequality, compact $\mathrm{O}(n)$ distance
   minimization along segments avoiding pairwise intersections of critical trace hyperplanes, and
   the Sylvester-operator factorization $\mathcal{Q}(X) = -\langle X, L_B L_C^{-1} L_A X \rangle$ of
   the second variation.
2. **`Mathoverflow313075.periodic_weylVector_tiling`**: For every $n \ge 2$, the family
   $T_m = Q(a_m, \rho_n)$ (`Mathoverflow313075.weylTile m`) centered at
   $a_m = \rho_n + \sum_k m_k \omega_k \in P_n$ (`Mathoverflow313075.tileCenter m`) for
   $m : \mathrm{Fin}(n - 1) \to \mathbb{N}$ is an injective, locally finite cover of $P_n$, equally
   realized by real symmetric matrices, with $a_m \in \mathrm{int}(T_m)$, pairwise disjoint
   interiors, and untruncated periodic interior tiles $T_m = a_m + \Pi_{n-1} \subset P_n$ whenever
   $m_k \ge 1$ for all $k$.
3. **`Mathoverflow313075.mathoverflow_313075`**: Unconditional affirmative answer to MathOverflow
   question 313075 for every $n \ge 2$.

All theorems use strictly standard axioms `[propext, Classical.choice, Quot.sound]` (zero `sorry`,
zero custom axioms, zero `decide` tactic or `native_decide`, zero `maxHeartbeats` overrides) and the
single Mathlib import `Mathlib.Analysis.Matrix.Spectrum`.

## Repository Layout

- `Challenge.lean` — concise human-auditable statement module (193 lines).
- `Solution.lean` — re-exports `Mathoverflow313075` for mechanical verification by `lake comparator`.
- `Mathoverflow313075.lean` — complete self-contained Lean 4 formalization (6,459 lines).
- `paper/mathoverflow_313075.tex`, `paper/mathoverflow_313075.pdf` — standalone 12-page AMS LaTeX paper and compiled PDF.
- `comparator.json` — `lake comparator` verification specification (4 exported theorems).
- `formalization.yaml` — structured provenance, source alignment, and AI-assistance metadata.
- `LICENSE` — Apache License 2.0.

## Verification

```bash
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb
lake exe cache get
lake build
./scripts/verify-comparator.sh
```

Structured according to [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate)
for registration at [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
