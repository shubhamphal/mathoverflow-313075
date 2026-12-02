module

public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

namespace Mathoverflow313075

open Matrix Set
open scoped BigOperators

/-- The trace-zero hyperplane `{x : Fin n → ℝ // ∑ i, x i = 0}`. -/
abbrev TraceZero (n : ℕ) := {x : Fin n → ℝ // ∑ i, x i = 0}

/-- The dominant Weyl chamber of nondecreasing trace-zero vectors. -/
def chamber (n : ℕ) : Set (TraceZero n) := {x | Monotone x.val}

/-- The eigenvalues of an `n × n` complex Hermitian matrix listed in nondecreasing order. -/
noncomputable def increasingSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i => hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

/-- The Horn polytope of ordered spectra of sums `A + B` of `n × n` complex Hermitian matrices
with ordered spectra `a` and `b`. -/
def hornPolytope {n : ℕ} (a b : TraceZero n) : Set (TraceZero n) :=
  {c | ∃ (A B : Matrix (Fin n) (Fin n) ℂ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (hSum : (A + B).IsHermitian),
    increasingSpectrum hA = a.val ∧
      increasingSpectrum hB = b.val ∧ increasingSpectrum hSum = c.val}

/-- The eigenvalues of an `n × n` real symmetric matrix listed in nondecreasing order. -/
noncomputable def realIncreasingSpectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) : Fin n → ℝ :=
  fun i => hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i.rev)

/-- The real symmetric Horn polytope of ordered spectra of sums `A + B` of `n × n` real symmetric
matrices with ordered spectra `a` and `b`. -/
def realHornPolytope {n : ℕ} (a b : TraceZero n) : Set (TraceZero n) :=
  {c | ∃ (A B : Matrix (Fin n) (Fin n) ℝ)
      (hA : A.IsHermitian) (hB : B.IsHermitian) (hSum : (A + B).IsHermitian),
    realIncreasingSpectrum hA = a.val ∧
      realIncreasingSpectrum hB = b.val ∧ realIncreasingSpectrum hSum = c.val}

/-- Coordinate vector of the Weyl vector `ρ_n`, given by `(ρ_n)_i = i - (n - 1) / 2`. -/
noncomputable def weylVec (n : ℕ) : Fin n → ℝ :=
  fun i => (i.val : ℝ) - ((n : ℝ) - 1) / 2

lemma sum_nat_range_real (n : ℕ) :
    ∑ i : Fin n, (i.val : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_add, Nat.cast_one]
    ring

/-- The coordinates of `weylVec n` sum to zero. -/
lemma sum_weylVec (n : ℕ) : ∑ i : Fin n, weylVec n i = 0 := by
  simp only [weylVec, Finset.sum_sub_distrib, sum_nat_range_real, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The Weyl vector `ρ_n` as an element of `TraceZero n`. -/
noncomputable def weylVector (n : ℕ) : TraceZero n :=
  ⟨weylVec n, sum_weylVec n⟩

/-- Coordinate vector of the `k`-th scaled fundamental weight `ω_k` of type `A_{n-1}`, equal to
`-(n - (k + 1))` on the first `k + 1` coordinates and `k + 1` on the remaining coordinates. -/
noncomputable def fundamentalWeightVec (n : ℕ) (k : Fin (n - 1)) : Fin n → ℝ :=
  fun i => if i.val < k.val + 1 then -((n : ℝ) - ((k.val : ℝ) + 1)) else ((k.val : ℝ) + 1)

/-- The center `ρ_n + ∑ k, m_k ω_k` of the tile indexed by `m : Fin (n - 1) → ℕ`. -/
noncomputable def tileCenterVec {n : ℕ} (m : Fin (n - 1) → ℕ) : Fin n → ℝ :=
  fun i => weylVec n i + ∑ k : Fin (n - 1), (m k : ℝ) * fundamentalWeightVec n k i

lemma card_filter_val_lt (n r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter (fun i : Fin n => i.val < r)).card = r := by
  have hbij : (Finset.univ.filter (fun i : Fin n => i.val < r)).card = (Finset.range r).card := by
    refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    · intro i₁ _ i₂ _ h
      exact Fin.ext h
    · intro j hj
      have hjr : j < r := Finset.mem_range.mp hj
      exact ⟨⟨j, lt_of_lt_of_le hjr hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma sum_fundamentalWeightVec (n : ℕ) (k : Fin (n - 1)) :
    ∑ i : Fin n, fundamentalWeightVec n k i = 0 := by
  have hk : k.val + 1 ≤ n := Nat.succ_le_of_lt (lt_of_lt_of_le k.isLt (Nat.sub_le n 1))
  let S : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k.val + 1)
  have hS : S.card = k.val + 1 := card_filter_val_lt n (k.val + 1) hk
  have hSc : Sᶜ.card = n - (k.val + 1) := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  have hsplit : ∑ i : Fin n, fundamentalWeightVec n k i =
      (∑ i ∈ S, fundamentalWeightVec n k i) + (∑ i ∈ Sᶜ, fundamentalWeightVec n k i) := by
    rw [Finset.sum_add_sum_compl]
  rw [hsplit]
  have h1 : ∑ i ∈ S, fundamentalWeightVec n k i =
      (S.card : ℝ) * (-((n : ℝ) - ((k.val : ℝ) + 1))) := by
    calc ∑ i ∈ S, fundamentalWeightVec n k i
        = ∑ _i ∈ S, (-((n : ℝ) - ((k.val : ℝ) + 1))) :=
          Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_filter.mp hi).2
      _ = (S.card : ℝ) * (-((n : ℝ) - ((k.val : ℝ) + 1))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ i ∈ Sᶜ, fundamentalWeightVec n k i = (Sᶜ.card : ℝ) * ((k.val : ℝ) + 1) := by
    calc ∑ i ∈ Sᶜ, fundamentalWeightVec n k i
        = ∑ _i ∈ Sᶜ, ((k.val : ℝ) + 1) :=
          Finset.sum_congr rfl fun i hi => if_neg fun h =>
            (Finset.mem_compl.mp hi) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
      _ = (Sᶜ.card : ℝ) * ((k.val : ℝ) + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h1, h2, hS, hSc, Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring

/-- The coordinates of `tileCenterVec m` sum to zero. -/
lemma sum_tileCenterVec {n : ℕ} (m : Fin (n - 1) → ℕ) :
    ∑ i : Fin n, tileCenterVec m i = 0 := by
  change ∑ i : Fin n, (weylVec n i + ∑ k, (m k : ℝ) * fundamentalWeightVec n k i) = 0
  rw [Finset.sum_add_distrib, sum_weylVec, zero_add, Finset.sum_comm]
  exact Finset.sum_eq_zero fun k _ => by rw [← Finset.mul_sum, sum_fundamentalWeightVec, mul_zero]

/-- The tile center `ρ_n + ∑ k, m_k ω_k` as an element of `TraceZero n`. -/
noncomputable def tileCenter {n : ℕ} (m : Fin (n - 1) → ℕ) : TraceZero n :=
  ⟨tileCenterVec m, sum_tileCenterVec m⟩

/-- The regular permutohedron `Π_{n-1}` associated with the Weyl vector `ρ_n`, defined in its
majorization (facet) description on the trace-zero hyperplane. -/
def weylPermutohedron (n : ℕ) : Set (Fin n → ℝ) :=
  {x | ∑ i : Fin n, x i = 0 ∧
    ∀ K : Finset (Fin n),
      -((K.card : ℝ) * ((n : ℝ) - (K.card : ℝ))) / 2 ≤ ∑ k ∈ K, x k}

/-- The `m`-th canonical Weyl-vector Horn tile `hornPolytope (tileCenter m) (weylVector n)`. -/
def weylTile {n : ℕ} (m : Fin (n - 1) → ℕ) : Set (TraceZero n) :=
  hornPolytope (tileCenter m) (weylVector n)

/-- **Exact real-symmetric Weyl-vector Horn polytope identity.** For every `a ∈ TraceZero n` with
unit adjacent gaps `a_{i+1} - a_i ≥ 1`, the real symmetric Horn polytope
`realHornPolytope a (weylVector n)` coincides with `{c ∈ chamber n | c - a ∈ weylPermutohedron n}`.
-/
theorem realHornPolytope_weylVector {n : ℕ} (a : TraceZero n)
    (ha_gap : ∀ i j : Fin n, i.val + 1 = j.val → 1 ≤ a.val j - a.val i) :
    realHornPolytope a (weylVector n) =
      {c | c ∈ chamber n ∧ c.val - a.val ∈ weylPermutohedron n} := by
  sorry

/-- **Exact Hermitian Weyl-vector Horn polytope identity.** For every `a ∈ TraceZero n` with unit
adjacent gaps `a_{i+1} - a_i ≥ 1`, the complex Hermitian Horn polytope
`hornPolytope a (weylVector n)` coincides with `{c ∈ chamber n | c - a ∈ weylPermutohedron n}` (and
therefore equals `realHornPolytope a (weylVector n)`). -/
theorem hornPolytope_weylVector {n : ℕ} (a : TraceZero n)
    (ha_gap : ∀ i j : Fin n, i.val + 1 = j.val → 1 ≤ a.val j - a.val i) :
    hornPolytope a (weylVector n) =
      {c | c ∈ chamber n ∧ c.val - a.val ∈ weylPermutohedron n} := by
  sorry

/-- **Canonical periodic Weyl-vector Horn tessellation of the dominant Weyl chamber.** For every
`n ≥ 2`, the injective family `m ↦ weylTile m = hornPolytope (tileCenter m) (weylVector n)` indexed
by `m : Fin (n - 1) → ℕ` (with `tileCenter m ∈ chamber n` and `weylVector n ∈ chamber n`) is a
locally finite cover of `chamber n`, equally realized by real symmetric matrices, such that each
`weylTile m` contains `tileCenter m` in its interior, distinct tiles have disjoint interiors, and
every strictly positive index `m` yields a full congruent translate of `weylPermutohedron n`. -/
theorem periodic_weylVector_tiling (n : ℕ) (hn : 2 ≤ n) :
    (⋃ m : Fin (n - 1) → ℕ, weylTile m) = chamber n ∧
    LocallyFinite (weylTile (n := n)) ∧
    Function.Injective (weylTile (n := n)) ∧
    weylVector n ∈ chamber n ∧
    (∀ m : Fin (n - 1) → ℕ,
      tileCenter m ∈ chamber n ∧
      tileCenter m ∈ interior (weylTile m) ∧
      weylTile m = realHornPolytope (tileCenter m) (weylVector n)) ∧
    (∀ m₁ m₂ : Fin (n - 1) → ℕ, m₁ ≠ m₂ →
      Disjoint (interior (weylTile m₁)) (interior (weylTile m₂))) ∧
    (∀ m : Fin (n - 1) → ℕ, (∀ k : Fin (n - 1), 1 ≤ m k) →
      weylTile m = {c : TraceZero n | c.val - (tileCenter m).val ∈ weylPermutohedron n}) := by
  sorry

/-- **Affirmative resolution of MathOverflow 313075 (Denis Serre, 2018).** For every `n ≥ 2`, the
dominant Weyl chamber `chamber n ⊆ TraceZero n` admits a locally finite tessellation by Horn
polytopes `hornPolytope a b` (`a, b ∈ chamber n`) with nonempty, pairwise disjoint interiors. -/
theorem mathoverflow_313075 :
    ∀ n : ℕ, 2 ≤ n →
      ∃ tiles : Set (Set (TraceZero n)),
        (⋃ tile : tiles, tile.val) = chamber n ∧
        LocallyFinite (fun tile : tiles => tile.val) ∧
        (∀ tile ∈ tiles, (interior tile).Nonempty ∧
          ∃ a ∈ chamber n, ∃ b ∈ chamber n, tile = hornPolytope a b) ∧
        tiles.Pairwise (fun u v => Disjoint (interior u) (interior v)) := by
  sorry

end Mathoverflow313075

end
