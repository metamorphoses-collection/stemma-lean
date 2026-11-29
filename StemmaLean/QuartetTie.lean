/-
The tie case of the quartet coding theorem (Proposition quartet of the mathematical paper; the
case left open in `CodingLimit.lean`, whose `quartet_consistency` and `quartet_false_selected`
need a strict maximum).

At a tie between `12|34` and a false split `τ` with common positive expected support `a`, the
per-unit difference of the two indicators is `±1` with probability `a` each and `0` otherwise
(they are never both `1`, by exclusivity).  The partial sums form a lazy symmetric walk, and the
probability that `τ` strictly outscores `12|34` tends to `1/2`.

* `symmetric_walk`: independent steps `D_u ∈ {-1, 0, 1}`, `P(D_u = ±1) = a > 0`; then
  `P(∑_{u<L} D_u < 0) → 1/2` and `P(∑_{u<L} D_u > 0) → 1/2`.  Proof: the law of the walk is the
  convolution recursion `p_{L+1}(k) = a p_L(k-1) + (1-2a) p_L(k) + a p_L(k+1)` (independence of the
  partial sum and the next step); the cosine coefficients `(2π)⁻¹ ∫_{-π}^{π} φ(t)^L cos(kt) dt`
  of `φ(t) = 1 - 2a + 2a cos t` satisfy the same recursion and initial condition, so they are the
  law.  They are even in `k` (symmetry), and `P(S_L = 0) = (2π)⁻¹ ∫ φ^L → 0` by dominated
  convergence (`|φ| < 1` off `{0, π}`).
* `quartet_tie`: for `τ ∈ {13|24, 14|23}`, `{0,1}` indicators, exclusive, independent across
  units (as vectors), means `a > 0`: the probability that `τ` strictly outscores `12|34` tends to
  `1/2`, and the failure event of `quartet_consistency` eventually has probability `> c` for every
  `c < 1/2`.
* `quartet_true_absent`: `m₁₂ = 0`; the failure event has probability one (via `S = ∅`).
* `quartet_tie_inconsistent`: both cases together, for any common mean `a`; the failure
  probability does not tend to zero.
* `long_branch_tie`: the boundary `(1 - r) p₁ p₃ = r (2 - p₁ - p₃)` of Corollary 4.5 under the
  irreversible model, where `m₁₂ = m₁₃`.

The failure event is the one of `quartet_consistency`, with units indexed by `ℕ` and the sums over
`range L` (normalised by `L`, as there).  The hypotheses are stronger than those of
`quartet_false_selected`: `{0,1}` values (not `[0,1]`), exclusivity of `12|34` and `τ` within a
unit, and mutual (not pairwise) independence across units; identical distribution is not needed,
only equal means.
-/
import Mathlib
import StemmaLean.CodingLimit

open MeasureTheory ProbabilityTheory Finset Filter Topology Real

namespace Stemma.QuartetTie

/-! ### The Fourier side: `φ(t)^L` and its cosine coefficients -/

/-- The characteristic function of one step, `φ(t) = 1 - 2a + 2a cos t`. -/
noncomputable def phi (a t : ℝ) : ℝ := 1 - 2 * a + 2 * a * cos t

/-- The `k`-th cosine coefficient of `φ^L` on `[-π, π]`, normalised by `2π`. -/
noncomputable def coef (a : ℝ) (L : ℕ) (k : ℤ) : ℝ :=
  (∫ t in (-π)..π, phi a t ^ L * cos (k * t)) / (2 * π)

lemma integral_cos_int (k : ℤ) :
    ∫ t in (-π)..π, cos (k * t) = if k = 0 then 2 * π else 0 := by
  split_ifs with hk
  · subst hk; simp; ring
  · have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
    rw [intervalIntegral.integral_comp_mul_left (fun t => cos t) hk', integral_cos]
    have : (k : ℝ) * π = (k : ℤ) * π := rfl
    rw [mul_neg, sin_neg, sin_int_mul_pi]; simp

lemma coef_zero (a : ℝ) (k : ℤ) : coef a 0 k = if k = 0 then 1 else 0 := by
  unfold coef
  simp only [pow_zero, one_mul, integral_cos_int]
  split_ifs
  · field_simp [pi_pos.ne']
  · simp

lemma phi_mul_cos (a t : ℝ) (L : ℕ) (k : ℤ) :
    phi a t ^ (L + 1) * cos (k * t) =
      a * (phi a t ^ L * cos (((k - 1 : ℤ) : ℝ) * t)) +
      (1 - 2 * a) * (phi a t ^ L * cos (k * t)) +
      a * (phi a t ^ L * cos (((k + 1 : ℤ) : ℝ) * t)) := by
  push_cast
  have e1 : ((k : ℝ) - 1) * t = k * t - t := by ring
  have e2 : ((k : ℝ) + 1) * t = k * t + t := by ring
  rw [e1, e2, cos_sub, cos_add, pow_succ, phi]
  ring

lemma cont_term (a : ℝ) (L : ℕ) (k : ℤ) :
    Continuous fun t => phi a t ^ L * cos (k * t) := by
  unfold phi; fun_prop

lemma coef_succ (a : ℝ) (L : ℕ) (k : ℤ) :
    coef a (L + 1) k = a * coef a L (k - 1) + (1 - 2 * a) * coef a L k + a * coef a L (k + 1) := by
  unfold coef
  simp_rw [phi_mul_cos]
  have i1 := (cont_term a L (k - 1)).intervalIntegrable (μ := volume) (-π) π
  have i2 := (cont_term a L k).intervalIntegrable (μ := volume) (-π) π
  have i3 := (cont_term a L (k + 1)).intervalIntegrable (μ := volume) (-π) π
  rw [intervalIntegral.integral_add ((i1.const_mul a).add (i2.const_mul _)) (i3.const_mul a),
    intervalIntegral.integral_add (i1.const_mul a) (i2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

lemma coef_neg (a : ℝ) (L : ℕ) (k : ℤ) : coef a L (-k) = coef a L k := by
  unfold coef; push_cast; simp_rw [neg_mul, cos_neg]

/-- `|φ(t)| < 1` on `(-π, π)` away from `0`, for `0 < a ≤ 1/2`. -/
lemma abs_phi_lt (a t : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) (h1 : -π < t) (h2 : t < π)
    (h0 : t ≠ 0) : |phi a t| < 1 := by
  have hc1 : cos t < 1 := by
    have hle := cos_le_one t
    have hne : cos t ≠ 1 := fun e =>
      h0 ((cos_eq_one_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).mp e)
    exact lt_of_le_of_ne hle hne
  have hc2 : -1 < cos t := by
    have hpos : 0 < cos (t / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have := cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at this
    nlinarith [sq_pos_of_pos hpos]
  rw [abs_lt]; unfold phi
  constructor <;> nlinarith

lemma abs_phi_le (a t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) : |phi a t| ≤ 1 := by
  have := cos_le_one t; have := neg_one_le_cos t
  rw [abs_le]; unfold phi; constructor <;> nlinarith

/-- The zeroth coefficient tends to zero (dominated convergence). -/
lemma coef_zero_tendsto (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    Tendsto (fun L => coef a L 0) atTop (𝓝 0) := by
  have hae : ∀ᵐ t ∂(volume : Measure ℝ), t ≠ 0 ∧ t ≠ π := by
    have h0 : (volume : Measure ℝ) {0, π} = 0 := (Set.toFinite _).measure_zero _
    rw [ae_iff]; refine measure_mono_null (fun t ht => ?_) h0
    simp only [Set.mem_ofPred_eq, not_and_or, not_not] at ht
    rcases ht with h | h <;> simp [h]
  have H := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (l := atTop)
    (μ := volume) (a := -π) (b := π) (f := fun _ => (0 : ℝ))
    (F := fun L t => phi a t ^ L * cos (((0 : ℤ) : ℝ) * t)) (fun _ => 1)
    (Eventually.of_forall fun L => (cont_term a L 0).aestronglyMeasurable)
    (Eventually.of_forall fun L => ae_of_all _ fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) (abs_phi_le a t ha.le ha'))
        (abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
    intervalIntegrable_const
    (by
      filter_upwards [hae] with t ht hmem
      rw [Set.uIoc_of_le (by linarith [pi_pos])] at hmem
      have hlt : t < π := lt_of_le_of_ne hmem.2 ht.2
      have := abs_phi_lt a t ha ha' hmem.1 hlt ht.1
      simpa using tendsto_pow_atTop_nhds_zero_of_abs_lt_one this)
  simp only [intervalIntegral.integral_zero] at H
  simpa [coef] using H.div_const (2 * π)

/-! ### The symmetric walk -/

section walk

variable {Ω : Type*}

/-- The partial sum `S_L = ∑_{u < L} D_u`. -/
def walk (D : ℕ → Ω → ℝ) (L : ℕ) (ω : Ω) : ℝ := ∑ u ∈ range L, D u ω

lemma walk_succ (D : ℕ → Ω → ℝ) (L : ℕ) (ω : Ω) : walk D (L + 1) ω = walk D L ω + D L ω := by
  simp [walk, sum_range_succ]

lemma measurable_walk [MeasurableSpace Ω] {D : ℕ → Ω → ℝ} (hmeas : ∀ u, Measurable (D u))
    (L : ℕ) : Measurable (walk D L) := by
  unfold walk; exact Finset.measurable_sum (range L) fun u _ => hmeas u

lemma walk_int {D : ℕ → Ω → ℝ} (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) (L : ℕ)
    (ω : Ω) : ∃ k : ℤ, walk D L ω = k ∧ -(L : ℤ) ≤ k ∧ k ≤ L := by
  induction L with
  | zero => exact ⟨0, by simp [walk]⟩
  | succ L ih =>
    obtain ⟨k, hk, h1, h2⟩ := ih
    rw [walk_succ, hk]
    rcases hval L ω with h | h | h <;> rw [h]
    · exact ⟨k - 1, by push_cast; ring, by omega, by omega⟩
    · exact ⟨k, by simp, by omega, by omega⟩
    · exact ⟨k + 1, by push_cast; ring, by omega, by omega⟩

section prob

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D : ℕ → Ω → ℝ}

lemma mset_walk_eq (hmeas : ∀ u, Measurable (D u)) (L : ℕ) (x : ℝ) :
    MeasurableSet {ω | walk D L ω = x} :=
  measurableSet_eq_fun (measurable_walk hmeas L) measurable_const

lemma mset_step (hmeas : ∀ u, Measurable (D u)) (L : ℕ) (x e : ℝ) :
    MeasurableSet {ω | walk D L ω = x ∧ D L ω = e} :=
  (mset_walk_eq hmeas L x).inter (measurableSet_eq_fun (hmeas L) measurable_const)

omit [IsProbabilityMeasure μ] in
/-- The partial sum `S_L` is independent of the next step. -/
lemma step_indep (hmeas : ∀ u, Measurable (D u)) (hind : iIndepFun D μ) (L : ℕ) (x e : ℝ) :
    μ.real {ω | walk D L ω = x ∧ D L ω = e} =
      μ.real {ω | walk D L ω = x} * μ.real {ω | D L ω = e} := by
  have h := (hind.indepFun_finsetSum_of_notMem hmeas (s := range L) (i := L) (by simp)
    ).measure_inter_preimage_eq_mul {x} {e} (measurableSet_singleton x)
    (measurableSet_singleton e)
  have e1 : (∑ j ∈ range L, D j) ⁻¹' {x} = {ω | walk D L ω = x} := by
    ext ω; simp [walk, Finset.sum_apply]
  have e2 : D L ⁻¹' {e} = {ω | D L ω = e} := rfl
  have e3 : {ω | walk D L ω = x ∧ D L ω = e} = {ω | walk D L ω = x} ∩ {ω | D L ω = e} := rfl
  rw [e1, e2] at h
  rw [e3, measureReal_def, h, ENNReal.toReal_mul]; rfl

lemma prob_step_zero (hmeas : ∀ u, Measurable (D u))
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) {a : ℝ}
    (hp : ∀ u, μ.real {ω | D u ω = 1} = a) (hm : ∀ u, μ.real {ω | D u ω = -1} = a) (u : ℕ) :
    μ.real {ω | D u ω = 0} = 1 - 2 * a := by
  have hu : (Set.univ : Set Ω) = ({ω | D u ω = -1} ∪ {ω | D u ω = 0}) ∪ {ω | D u ω = 1} := by
    ext ω; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    rcases hval u ω with h | h | h <;> simp [h]
  have ms : ∀ c : ℝ, MeasurableSet {ω | D u ω = c} := fun c =>
    measurableSet_eq_fun (hmeas u) measurable_const
  have h := congrArg μ.real hu
  rw [probReal_univ, measureReal_union _ (ms 1), measureReal_union _ (ms 0), hp, hm] at h
  · linarith
  · rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1] at h2; norm_num at h2
  · rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h1] at h2 <;> norm_num at h2

/-- The convolution identity `p_{L+1}(x) = a p_L(x-1) + (1-2a) p_L(x) + a p_L(x+1)`. -/
lemma pmf_succ (hmeas : ∀ u, Measurable (D u)) (hind : iIndepFun D μ)
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) {a : ℝ}
    (hp : ∀ u, μ.real {ω | D u ω = 1} = a) (hm : ∀ u, μ.real {ω | D u ω = -1} = a)
    (L : ℕ) (x : ℝ) :
    μ.real {ω | walk D (L + 1) ω = x} = a * μ.real {ω | walk D L ω = x - 1} +
      (1 - 2 * a) * μ.real {ω | walk D L ω = x} + a * μ.real {ω | walk D L ω = x + 1} := by
  have hu : {ω | walk D (L + 1) ω = x} = ({ω | walk D L ω = x - 1 ∧ D L ω = 1} ∪
      {ω | walk D L ω = x ∧ D L ω = 0}) ∪ {ω | walk D L ω = x + 1 ∧ D L ω = -1} := by
    ext ω; simp only [walk_succ, Set.mem_union, Set.mem_ofPred_eq]
    rcases hval L ω with h | h | h <;> rw [h] <;> norm_num <;> constructor <;> intro H <;> linarith
  rw [hu, measureReal_union _ (mset_step hmeas L _ _), measureReal_union _ (mset_step hmeas L _ _),
    step_indep hmeas hind, step_indep hmeas hind, step_indep hmeas hind, hp, hm,
    prob_step_zero hmeas hval hp hm]
  · ring
  · rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; rw [h1.2] at h2; norm_num at h2
  · rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq] at h1 h2
    rcases h1 with h1 | h1 <;> rw [h1.2] at h2 <;> norm_num at h2

/-- The law of the walk is given by the cosine coefficients of `φ^L`. -/
lemma pmf_eq_coef (hmeas : ∀ u, Measurable (D u)) (hind : iIndepFun D μ)
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) {a : ℝ}
    (hp : ∀ u, μ.real {ω | D u ω = 1} = a) (hm : ∀ u, μ.real {ω | D u ω = -1} = a)
    (L : ℕ) (k : ℤ) : μ.real {ω | walk D L ω = k} = coef a L k := by
  induction L generalizing k with
  | zero =>
    rw [coef_zero]
    by_cases hk : k = 0
    · subst hk; simp [walk]
    · have : (0 : ℝ) ≠ k := by exact_mod_cast (Ne.symm hk)
      simp [walk, this, hk]
  | succ L ih =>
    rw [pmf_succ hmeas hind hval hp hm, coef_succ, ← ih, ← ih, ← ih]
    push_cast; ring

lemma prob_neg_sum (hmeas : ∀ u, Measurable (D u))
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) (L : ℕ) :
    μ.real {ω | walk D L ω < 0} = ∑ k ∈ Icc (-(L : ℤ)) (-1), μ.real {ω | walk D L ω = k} := by
  have hu : {ω | walk D L ω < 0} = ⋃ k ∈ Icc (-(L : ℤ)) (-1), {ω | walk D L ω = k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc, exists_prop]
    obtain ⟨k, hk, h1, h2⟩ := walk_int hval L ω
    rw [hk]; constructor
    · intro h; refine ⟨k, ⟨h1, ?_⟩, rfl⟩
      have : k < 0 := by exact_mod_cast h
      omega
    · rintro ⟨j, ⟨-, hj⟩, e⟩
      have : (j : ℝ) ≤ -1 := by exact_mod_cast hj
      rw [e]; linarith
  rw [hu, measureReal_biUnion_finset]
  · intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro ω hi hj
    simp only [Set.mem_ofPred_eq] at hi hj
    exact hij (by exact_mod_cast hi.symm.trans hj)
  · exact fun k _ => mset_walk_eq hmeas L k

lemma prob_pos_sum (hmeas : ∀ u, Measurable (D u))
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) (L : ℕ) :
    μ.real {ω | 0 < walk D L ω} = ∑ k ∈ Icc (1 : ℤ) L, μ.real {ω | walk D L ω = k} := by
  have hu : {ω | 0 < walk D L ω} = ⋃ k ∈ Icc (1 : ℤ) L, {ω | walk D L ω = k} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_Icc, exists_prop]
    obtain ⟨k, hk, h1, h2⟩ := walk_int hval L ω
    rw [hk]; constructor
    · intro h; refine ⟨k, ⟨?_, h2⟩, rfl⟩
      have : 0 < k := by exact_mod_cast h
      omega
    · rintro ⟨j, ⟨hj, -⟩, e⟩
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj
      rw [e]; linarith
  rw [hu, measureReal_biUnion_finset]
  · intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro ω hi hj
    simp only [Set.mem_ofPred_eq] at hi hj
    exact hij (by exact_mod_cast hi.symm.trans hj)
  · exact fun k _ => mset_walk_eq hmeas L k

/-- Symmetry and the decomposition `P(S < 0) = (1 - P(S = 0)) / 2`. -/
lemma prob_neg_eq (hmeas : ∀ u, Measurable (D u)) (hind : iIndepFun D μ)
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) {a : ℝ}
    (hp : ∀ u, μ.real {ω | D u ω = 1} = a) (hm : ∀ u, μ.real {ω | D u ω = -1} = a) (L : ℕ) :
    μ.real {ω | walk D L ω < 0} = (1 - coef a L 0) / 2 ∧
      μ.real {ω | 0 < walk D L ω} = (1 - coef a L 0) / 2 := by
  have hsym : μ.real {ω | walk D L ω < 0} = μ.real {ω | 0 < walk D L ω} := by
    rw [prob_neg_sum hmeas hval, prob_pos_sum hmeas hval]
    simp_rw [pmf_eq_coef hmeas hind hval hp hm]
    refine sum_nbij' (fun k => -k) (fun k => -k) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · intro k _; exact neg_neg k
    · intro k _; exact neg_neg k
    · intro k _; rw [coef_neg]
  have hu : (Set.univ : Set Ω) =
      ({ω | walk D L ω < 0} ∪ {ω | 0 < walk D L ω}) ∪ {ω | walk D L ω = ((0 : ℤ) : ℝ)} := by
    ext ω; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff, Int.cast_zero]
    rcases lt_trichotomy (walk D L ω) 0 with h | h | h <;> simp [h]
  have h := congrArg μ.real hu
  rw [probReal_univ, measureReal_union _ (mset_walk_eq hmeas L _),
    measureReal_union _ (measurableSet_lt measurable_const (measurable_walk hmeas L)),
    pmf_eq_coef hmeas hind hval hp hm] at h
  · constructor <;> linarith
  · rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2; linarith
  · rw [Set.disjoint_left]; intro ω h1 h2
    simp only [Set.mem_union, Set.mem_ofPred_eq, Int.cast_zero] at h1 h2
    rcases h1 with h1 | h1 <;> linarith

end prob

/-- **The symmetric walk at a tie.**  Independent steps `D_u ∈ {-1, 0, 1}` with
`P(D_u = 1) = P(D_u = -1) = a > 0`: the probability that the partial sum `∑_{u<L} D_u` is
negative tends to `1/2`, and so does the probability that it is positive.  Symmetry is the
convolution identity; `P(S_L = 0) = (2π)⁻¹ ∫_{-π}^{π} φ(t)^L dt → 0` with
`φ(t) = 1 - 2a + 2a cos t`, by dominated convergence. -/
theorem symmetric_walk {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (D : ℕ → Ω → ℝ) (hmeas : ∀ u, Measurable (D u)) (hind : iIndepFun D μ)
    (hval : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1) (a : ℝ) (ha : 0 < a)
    (hp : ∀ u, μ.real {ω | D u ω = 1} = a) (hm : ∀ u, μ.real {ω | D u ω = -1} = a) :
    Tendsto (fun L => μ.real {ω | ∑ u ∈ range L, D u ω < 0}) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun L => μ.real {ω | 0 < ∑ u ∈ range L, D u ω}) atTop (𝓝 (1 / 2)) := by
  have ha' : a ≤ 1 / 2 := by
    have h0 := prob_step_zero hmeas hval hp hm 0
    have : 0 ≤ μ.real {ω | D 0 ω = 0} := measureReal_nonneg
    linarith
  have hlim : Tendsto (fun L => (1 - coef a L 0) / 2) atTop (𝓝 (1 / 2)) := by
    have := ((tendsto_const_nhds (x := (1 : ℝ))).sub (coef_zero_tendsto a ha ha')).div_const 2
    simpa using this
  constructor
  · refine hlim.congr fun L => ?_
    exact ((prob_neg_eq hmeas hind hval hp hm L).1).symm
  · refine hlim.congr fun L => ?_
    exact ((prob_neg_eq hmeas hind hval hp hm L).2).symm

end walk

/-! ### The tie on the quartet -/

section quartet

open Stemma.Splits Stemma.CodingLimit

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- For a `{0,1}`-valued indicator, the mean is the probability of `1`. -/
lemma integral_eq_prob_one {f : Ω → ℝ} (hf : Measurable f) (hv : ∀ ω, f ω = 0 ∨ f ω = 1) :
    μ[f] = μ.real {ω | f ω = 1} := by
  have e : f = Set.indicator {ω | f ω = 1} 1 := by
    funext ω; rcases hv ω with h | h <;> simp [Set.indicator, h]
  calc μ[f] = μ[Set.indicator {ω | f ω = 1} (1 : Ω → ℝ)] := by conv_lhs => rw [e]
    _ = μ.real {ω | f ω = 1} :=
      integral_indicator_one (measurableSet_eq_fun hf measurable_const)

/-- Two exclusive `{0,1}` indicators with the same mean `a > 0`, independent across units: the
probability that the second strictly outscores the first tends to `1/2`. -/
theorem tie_two (Y : Finset (Fin 4) → ℕ → Ω → ℝ) (σ τ : Finset (Fin 4))
    (hmeas : ∀ σ u, Measurable (Y σ u)) (hval : ∀ σ u ω, Y σ u ω = 0 ∨ Y σ u ω = 1)
    (hexcl : ∀ u ω, Y σ u ω * Y τ u ω = 0) (hind : iIndepFun (fun u ω ρ => Y ρ u ω) μ)
    (a : ℝ) (ha : 0 < a) (hσ : ∀ u, μ[Y σ u] = a) (hτ : ∀ u, μ[Y τ u] = a) :
    Tendsto (fun L => μ.real {ω | ∑ u ∈ range L, Y σ u ω < ∑ u ∈ range L, Y τ u ω}) atTop
      (𝓝 (1 / 2)) := by
  set D : ℕ → Ω → ℝ := fun u ω => Y σ u ω - Y τ u ω with hDdef
  have hDm : ∀ u, Measurable (D u) := fun u => (hmeas σ u).sub (hmeas τ u)
  have hDi : iIndepFun D μ :=
    hind.comp (fun _ v => v σ - v τ) (fun _ => (measurable_pi_apply _).sub (measurable_pi_apply _))
  have hDv : ∀ u ω, D u ω = -1 ∨ D u ω = 0 ∨ D u ω = 1 := by
    intro u ω
    have hx := hexcl u ω
    rcases hval σ u ω with h1 | h1 <;> rcases hval τ u ω with h2 | h2 <;>
      first | (norm_num [h1, h2] at hx; done) | norm_num [D, h1, h2]
  have hp : ∀ u, μ.real {ω | D u ω = 1} = a := by
    intro u
    have e : {ω | D u ω = 1} = {ω | Y σ u ω = 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, D]
      have hx := hexcl u ω
      rcases hval σ u ω with h1 | h1 <;> rcases hval τ u ω with h2 | h2 <;>
        first | (norm_num [h1, h2] at hx; done) | norm_num [h1, h2]
    rw [e, ← integral_eq_prob_one (hmeas σ u) (hval σ u), hσ]
  have hm : ∀ u, μ.real {ω | D u ω = -1} = a := by
    intro u
    have e : {ω | D u ω = -1} = {ω | Y τ u ω = 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, D]
      have hx := hexcl u ω
      rcases hval σ u ω with h1 | h1 <;> rcases hval τ u ω with h2 | h2 <;>
        first | (norm_num [h1, h2] at hx; done) | norm_num [h1, h2]
    rw [e, ← integral_eq_prob_one (hmeas τ u) (hval τ u), hτ]
  have H := (symmetric_walk D hDm hDi hDv a ha hp hm).1
  refine H.congr fun L => ?_
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, D, sum_sub_distrib, sub_neg]

lemma isSystem_single {τ : Finset (Fin 4)} (h : IsSide 3 τ) : IsSystem 3 {τ} :=
  ⟨fun A hA => by rw [mem_singleton.mp hA]; exact h,
    fun a ha b hb hab => absurd ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm) hab⟩

lemma isSystem_empty : IsSystem 3 (∅ : Finset (Finset (Fin 4))) :=
  ⟨fun A hA => absurd hA (notMem_empty A), fun a ha => absurd ha (notMem_empty a)⟩

lemma side13 : IsSide 3 s13 := by unfold IsSide Nontriv s13; decide
lemma side14 : IsSide 3 s14 := by unfold IsSide Nontriv s14; decide

omit [MeasurableSpace Ω] in
/-- At a tie the event that `τ` strictly outscores `12|34` lies in the failure event of
`quartet_consistency` (with the support normalised by `L`). -/
lemma tie_subset_fail (Y : Finset (Fin 4) → ℕ → Ω → ℝ) (τ : Finset (Fin 4))
    (hτ : τ = s13 ∨ τ = s14) (L : ℕ) :
    {ω | ∑ u ∈ range L, Y s12 u ω < ∑ u ∈ range L, Y τ u ω} ⊆
      {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L} := by
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine ⟨{τ}, isSystem_single (by rcases hτ with rfl | rfl; exacts [side13, side14]), ?_, ?_⟩
  · intro e
    have := singleton_injective e
    rcases hτ with rfl | rfl <;> revert this <;> decide
  · simp only [sum_singleton]
    exact div_le_div_of_nonneg_right hω.le (Nat.cast_nonneg L)

/-- **The tie case of Proposition (quartet), with units.**  Let the units propose `12|34` and a
false split `τ ∈ {13|24, 14|23}` through `{0,1}` indicators, never both in one unit
(exclusivity), independent across units, with a common expected support `a > 0`.  Then the
probability that `τ` strictly outscores `12|34` tends to `1/2`; hence, eventually, the failure
event of `quartet_consistency` (some system `S ≠ {12|34}` at least as heavy as `{12|34}`) has
probability above any `c < 1/2`, and the estimator is not consistent.  The report argues this in
text (the per-unit difference is `±1` with probability `a` each); here the limit `1/2` is proved
via the cosine coefficients of `φ^L`, `φ(t) = 1 - 2a + 2a cos t`. -/
theorem quartet_tie (Y : Finset (Fin 4) → ℕ → Ω → ℝ) (τ : Finset (Fin 4))
    (hτ : τ = s13 ∨ τ = s14)
    (hmeas : ∀ σ u, Measurable (Y σ u)) (hval : ∀ σ u ω, Y σ u ω = 0 ∨ Y σ u ω = 1)
    (hexcl : ∀ u ω, Y s12 u ω * Y τ u ω = 0) (hind : iIndepFun (fun u ω σ => Y σ u ω) μ)
    (a : ℝ) (ha : 0 < a) (h12 : ∀ u, μ[Y s12 u] = a) (hτm : ∀ u, μ[Y τ u] = a) :
    Tendsto (fun L => μ.real {ω | ∑ u ∈ range L, Y s12 u ω < ∑ u ∈ range L, Y τ u ω}) atTop
      (𝓝 (1 / 2)) ∧
    ∀ c < 1 / 2, ∀ᶠ L in atTop, c < μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L} := by
  have H := tie_two Y s12 τ hmeas hval hexcl hind a ha h12 hτm
  refine ⟨H, fun c hc => ?_⟩
  filter_upwards [H.eventually (lt_mem_nhds hc)] with L hL
  exact hL.trans_le (measureReal_mono (tie_subset_fail Y τ hτ L))

/-- **`m₁₂ = 0`: the true split is never selected.**  If the indicators of `12|34` are `{0,1}`
valued with mean zero, then almost surely no unit proposes it, the empty system is as heavy as
`{12|34}`, and the failure event of `quartet_consistency` has probability one for every `L`. -/
theorem quartet_true_absent (Y : Finset (Fin 4) → ℕ → Ω → ℝ)
    (hmeas : ∀ u, Measurable (Y s12 u)) (hval : ∀ u ω, Y s12 u ω = 0 ∨ Y s12 u ω = 1)
    (h12 : ∀ u, μ[Y s12 u] = 0) (L : ℕ) :
    μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L} = 1 := by
  have hz : ∀ u, ∀ᵐ ω ∂μ, Y s12 u ω = 0 := by
    intro u
    have hnn : 0 ≤ Y s12 u := fun ω => by rcases hval u ω with h | h <;> simp [h]
    have hint : Integrable (Y s12 u) μ :=
      Integrable.of_mem_Icc 0 1 (hmeas u).aemeasurable
        (ae_of_all _ fun ω => by rcases hval u ω with h | h <;> simp [h])
    exact (integral_eq_zero_iff_of_nonneg hnn hint).mp (h12 u)
  set A : Set Ω := {ω | ∀ u, Y s12 u ω = 0}
  have hA : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.iInter fun u => measurableSet_eq_fun (hmeas u) measurable_const
  have hAc : μ Aᶜ = 0 := by
    have : ∀ᵐ ω ∂μ, ω ∈ A := ae_all_iff.mpr hz
    rwa [ae_iff] at this
  have hA1 : μ.real A = 1 := by
    rw [measureReal_def, (prob_compl_eq_zero_iff hA).mp hAc]; rfl
  refine le_antisymm measureReal_le_one (hA1 ▸ measureReal_mono fun ω hω => ?_)
  refine ⟨∅, isSystem_empty, fun e => absurd e.symm (singleton_ne_empty _), ?_⟩
  simp only [sum_singleton, sum_empty]
  rw [sum_eq_zero fun u _ => hω u, zero_div]

/-- **Non-consistency at a tie, for any common expected support `a ≥ 0`.**  With the hypotheses
of `quartet_tie` but `a` only the common mean (so `a ≥ 0`), the failure event of
`quartet_consistency` eventually has probability above any `c < 1/2`, and its probability does
not tend to zero: `a > 0` is `quartet_tie`, `a = 0` is `quartet_true_absent`. -/
theorem quartet_tie_inconsistent (Y : Finset (Fin 4) → ℕ → Ω → ℝ) (τ : Finset (Fin 4))
    (hτ : τ = s13 ∨ τ = s14)
    (hmeas : ∀ σ u, Measurable (Y σ u)) (hval : ∀ σ u ω, Y σ u ω = 0 ∨ Y σ u ω = 1)
    (hexcl : ∀ u ω, Y s12 u ω * Y τ u ω = 0) (hind : iIndepFun (fun u ω σ => Y σ u ω) μ)
    (a : ℝ) (h12 : ∀ u, μ[Y s12 u] = a) (hτm : ∀ u, μ[Y τ u] = a) :
    (∀ c < 1 / 2, ∀ᶠ L in atTop, c < μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L}) ∧
    ¬ Tendsto (fun L : ℕ => μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L})
      atTop (𝓝 0) := by
  have ha0 : 0 ≤ a := by
    rw [← h12 0]
    exact integral_nonneg fun ω => by rcases hval s12 0 ω with h | h <;> simp [h]
  have hlow : ∀ c < 1 / 2, ∀ᶠ L in atTop, c < μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
      ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L} := by
    rcases ha0.lt_or_eq with ha | ha
    · exact (quartet_tie Y τ hτ hmeas hval hexcl hind a ha h12 hτm).2
    · intro c hc
      refine Eventually.of_forall fun L => ?_
      rw [quartet_true_absent Y (hmeas s12) (hval s12) (ha ▸ h12) L]
      linarith
  refine ⟨hlow, fun H => ?_⟩
  obtain ⟨L, h1, h2⟩ := ((hlow (1 / 4) (by norm_num)).and
    (H.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))).exists
  linarith

/-- **Corollary (textual long-branch zone), the boundary, with units.**  At the tie
`(1 - r) p₁ p₃ = r (2 - p₁ - p₃)`, the irreversible model gives `m₁₂ = m₁₃`.  For `{0,1}`
indicators with the expected supports `mQ`, exclusive between `12|34` and `13|24` and
independent across units, the estimator is not consistent: the failure event of
`long_branch_consistent` eventually has probability above any `c < 1/2`, and its probability does
not tend to zero.  (When the common support is `0`, `12|34` is never proposed.) -/
theorem long_branch_tie (r p₁ p₃ : ℝ) (h : (1 - r) * p₁ * p₃ = r * (2 - p₁ - p₃))
    (Y : Finset (Fin 4) → ℕ → Ω → ℝ)
    (hmeas : ∀ σ u, Measurable (Y σ u)) (hval : ∀ σ u ω, Y σ u ω = 0 ∨ Y σ u ω = 1)
    (hexcl : ∀ u ω, Y s12 u ω * Y s13 u ω = 0) (hind : iIndepFun (fun u ω σ => Y σ u ω) μ)
    (hmean : ∀ σ u, μ[Y σ u] = mQ r p₁ p₃ σ) :
    (∀ c < 1 / 2, ∀ᶠ L in atTop, c < μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L}) ∧
    ¬ Tendsto (fun L : ℕ => μ.real {ω | ∃ S, IsSystem 3 S ∧ S ≠ {s12} ∧
        ∑ σ ∈ {s12}, (∑ u ∈ range L, Y σ u ω) / L ≤ ∑ σ ∈ S, (∑ u ∈ range L, Y σ u ω) / L})
      atTop (𝓝 0) := by
  have heq : mQ r p₁ p₃ s13 = mQ r p₁ p₃ s12 := by
    rw [mQ12, mQ13, Quartet.m12, Quartet.m13]
    have key : (1 - (r:ℝ)) * (1 - p₃) * (1 - 0) * (r + (1 - r) * p₁ * 0) +
        (1 - r) * (1 - p₁) * (1 - 0) * (r + (1 - r) * p₃ * 0) -
        (1 - r) * (1 - r) * (p₁ * p₃ * (1 - 0) * (1 - 0) + 0 * 0 * (1 - p₁) * (1 - p₃)) =
        (1 - r) * (r * (2 - p₁ - p₃) - (1 - r) * p₁ * p₃) := by ring
    rw [h, sub_self, mul_zero] at key
    linarith
  exact quartet_tie_inconsistent Y s13 (Or.inl rfl) hmeas hval hexcl hind _ (hmean s12)
    (fun u => (hmean s13 u).trans heq)

end quartet

end Stemma.QuartetTie
