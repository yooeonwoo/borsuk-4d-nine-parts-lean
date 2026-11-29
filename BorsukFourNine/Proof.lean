/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import BorsukFourNine.Defs
public import Mathlib

@[expose] public section

/-!
# Lassak's 9-part Borsuk covering in ℝ⁴

This file gives a self-contained proof of `Borsuk.borsuk_conjecture.four.nine_parts`:
every bounded nontrivial subset of `ℝ^4` can be covered by 9 sets of strictly smaller diameter,
following Lassak's (1982) argument via Jung's theorem and an explicit 9-part cover of the
minimal enclosing ball intersected with a unit ball around a boundary point.
-/

open Metric Bornology Filter
open scoped EuclideanGeometry RealInnerProductSpace BigOperators

namespace LassakFour

/-- A set covered by a superset of the same extended diameter inherits a Borsuk cover. -/
private lemma hasBorsukCover_of_subset_of_ediam_eq {E : Type*} [PseudoEMetricSpace E]
    {k : ℕ} {s t : Set E} (hst : s ⊆ t) (heq : ediam s = ediam t)
    (ht : Borsuk.HasBorsukCover k t) : Borsuk.HasBorsukCover k s := by
  rcases ht with ⟨c, hcov, hsmall⟩
  exact ⟨c, hst.trans hcov, fun i => heq ▸ hsmall i⟩

/-- Extended diameter scales by at most `ENNReal.ofReal c` under positive scalar multiplication. -/
private lemma ediam_smul_image_le {c : ℝ} (hc : 0 < c) (t : Set (ℝ^4)) :
    ediam ((fun x : ℝ^4 => c • x) '' t) ≤ ENNReal.ofReal c * ediam t := by
  refine Metric.ediam_le ?_
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  have hdist : edist (c • x) (c • y) = ENNReal.ofReal c * edist x y := by
    rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hc.le, ENNReal.ofReal_mul hc.le]
  rw [hdist]
  exact mul_le_mul_right (Metric.edist_le_ediam_of_mem hx hy) _

/-- Extended diameter scales by `ENNReal.ofReal c` under positive scalar multiplication. -/
private lemma ediam_smul_image {c : ℝ} (hc : 0 < c) (t : Set (ℝ^4)) :
    ediam ((fun x : ℝ^4 => c • x) '' t) = ENNReal.ofReal c * ediam t := by
  refine le_antisymm (ediam_smul_image_le hc t) ?_
  have hinv : ediam t ≤ ENNReal.ofReal c⁻¹ * ediam ((fun x : ℝ^4 => c • x) '' t) := by
    have heq : t = (fun x : ℝ^4 => c⁻¹ • x) '' ((fun x : ℝ^4 => c • x) '' t) := by
      ext x
      simp only [Set.mem_image, exists_exists_and_eq_and]
      constructor
      · intro hx
        exact ⟨x, hx, by rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]⟩
      · rintro ⟨y, hy, rfl⟩
        rwa [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    conv_lhs => rw [heq]
    exact ediam_smul_image_le (inv_pos.mpr hc) _
  calc ENNReal.ofReal c * ediam t
      ≤ ENNReal.ofReal c * (ENNReal.ofReal c⁻¹ * ediam ((fun x : ℝ^4 => c • x) '' t)) :=
        mul_le_mul_right hinv _
    _ = ediam ((fun x : ℝ^4 => c • x) '' t) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne', ENNReal.ofReal_one,
          one_mul]

/-- Scaling by a positive constant preserves existence of a Borsuk cover. -/
private lemma hasBorsukCover_of_smul {k : ℕ} {d : ℝ} (hd : 0 < d) {s : Set (ℝ^4)}
    (h : Borsuk.HasBorsukCover k ((fun x : ℝ^4 => d⁻¹ • x) '' s)) :
    Borsuk.HasBorsukCover k s := by
  rcases h with ⟨c, hcov, hsmall⟩
  refine ⟨fun i => (fun x : ℝ^4 => d • x) '' c i, ?_, ?_⟩
  · intro x hx
    have hmem : d⁻¹ • x ∈ ⋃ i, c i := hcov ⟨x, hx, rfl⟩
    rcases Set.mem_iUnion.mp hmem with ⟨i, hi⟩
    refine Set.mem_iUnion.mpr ⟨i, d⁻¹ • x, hi, ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
  · intro i
    rw [ediam_smul_image hd]
    have hlt : ENNReal.ofReal d * ediam (c i) <
        ENNReal.ofReal d * ediam ((fun x : ℝ^4 => d⁻¹ • x) '' s) := by
      exact ENNReal.mul_lt_mul_right (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top (hsmall i)
    refine lt_of_lt_of_eq hlt ?_
    rw [ediam_smul_image (inv_pos.mpr hd), ← mul_assoc, ← ENNReal.ofReal_mul hd.le,
      mul_inv_cancel₀ hd.ne', ENNReal.ofReal_one, one_mul]

/-- The supremum distance from a point `z` to a set `K`. -/
private noncomputable def maxDist (K : Set (ℝ^4)) (z : ℝ^4) : ℝ :=
  sSup ((fun x => dist x z) '' K)

/-- For a compact nonempty set `K`, `maxDist K z` is attained at some point of `K`. -/
private lemma exists_maxDist_eq {K : Set (ℝ^4)} (hK : IsCompact K) (hne : K.Nonempty)
    (z : ℝ^4) : (∃ x ∈ K, dist x z = maxDist K z) ∧ ∀ x ∈ K, dist x z ≤ maxDist K z := by
  have hcont : ContinuousOn (fun x : ℝ^4 => dist x z) K :=
    (continuous_id.dist continuous_const).continuousOn
  obtain ⟨x₀, hx₀K, hx₀max⟩ := hK.exists_isMaxOn hne hcont
  have hbdd : BddAbove ((fun x => dist x z) '' K) :=
    ⟨dist x₀ z, by rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx⟩
  have hle : maxDist K z ≤ dist x₀ z :=
    csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hx₀max hx)
  have hge : dist x₀ z ≤ maxDist K z :=
    le_csSup hbdd ⟨x₀, hx₀K, rfl⟩
  have heq : dist x₀ z = maxDist K z := le_antisymm hge hle
  exact ⟨⟨x₀, hx₀K, heq⟩, fun x hx => heq ▸ hx₀max hx⟩

/-- `maxDist K` is 1-Lipschitz, hence continuous. -/
private lemma continuous_maxDist {K : Set (ℝ^4)} (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous (maxDist K) := by
  have hlip : LipschitzWith 1 (maxDist K) := by
    refine LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
    obtain ⟨⟨x₁, hx₁K, hx₁⟩, hle₁⟩ := exists_maxDist_eq hK hne z₁
    obtain ⟨⟨x₂, hx₂K, hx₂⟩, hle₂⟩ := exists_maxDist_eq hK hne z₂
    constructor
    · have h1 : dist x₂ z₂ ≤ dist x₂ z₁ + dist z₁ z₂ := dist_triangle x₂ z₁ z₂
      have h2 : dist x₂ z₁ ≤ maxDist K z₁ := hle₁ x₂ hx₂K
      linarith
    · have h1 : dist x₁ z₁ ≤ dist x₁ z₂ + dist z₂ z₁ := dist_triangle x₁ z₂ z₁
      have h2 : dist x₁ z₂ ≤ maxDist K z₂ := hle₂ x₁ hx₁K
      rw [dist_comm z₂ z₁] at h1
      linarith
  exact hlip.continuous

/-- Every compact nonempty set of diameter ≤ 1 has a global minimizer for `maxDist K`. -/
private lemma exists_min_enclosing_center {K : Set (ℝ^4)} (hK : IsCompact K) (hne : K.Nonempty)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1) :
    ∃ c : ℝ^4, ∀ z : ℝ^4, maxDist K c ≤ maxDist K z := by
  have ⟨x₀, hx₀K⟩ := hne
  have hball_cpt : IsCompact (closedBall x₀ 2) := isCompact_closedBall x₀ 2
  have hball_ne : (closedBall x₀ 2).Nonempty := ⟨x₀, mem_closedBall_self (by norm_num)⟩
  obtain ⟨c, hc_mem, hc_min⟩ :=
    hball_cpt.exists_isMinOn hball_ne (continuous_maxDist hK hne).continuousOn
  refine ⟨c, fun z => ?_⟩
  by_cases hz : z ∈ closedBall x₀ 2
  · exact hc_min hz
  · have hdist : 2 < dist z x₀ := by
      simpa [mem_closedBall] using hz
    have hzx₀ : dist x₀ z ≤ maxDist K z := (exists_maxDist_eq hK hne z).2 x₀ hx₀K
    have hx₀_le : maxDist K x₀ ≤ 1 := by
      obtain ⟨⟨y, hyK, hy⟩, _⟩ := exists_maxDist_eq hK hne x₀
      linarith [hdiam y hyK x₀ hx₀K]
    have hc_le : maxDist K c ≤ maxDist K x₀ := hc_min (mem_closedBall_self (by norm_num))
    rw [dist_comm] at hdist
    linarith

/-- Cauchy-Schwarz inequality on a finite set: `(∑ x ∈ t, w x) ^ 2 ≤ t.card * ∑ x ∈ t, w x ^ 2`. -/
private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (t : Finset α) (w : α → ℝ) :
    (∑ x ∈ t, w x) ^ 2 ≤ (t.card : ℝ) * ∑ x ∈ t, w x ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ t, ∑ y ∈ t, (w x - w y) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexpand : ∑ x ∈ t, ∑ y ∈ t, (w x - w y) ^ 2 =
      2 * (t.card : ℝ) * (∑ x ∈ t, w x ^ 2) - 2 * (∑ x ∈ t, w x) ^ 2 := by
    have h1 : ∀ x ∈ t, ∑ y ∈ t, (w x - w y) ^ 2 =
        (t.card : ℝ) * w x ^ 2 - 2 * w x * (∑ y ∈ t, w y) + ∑ y ∈ t, w y ^ 2 := by
      intro x _
      have hterm : ∀ y ∈ t, (w x - w y) ^ 2 = w x ^ 2 - 2 * w x * w y + w y ^ 2 := by
        intro y _; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hmid : ∑ x ∈ t, 2 * w x * (∑ y ∈ t, w y) = 2 * (∑ x ∈ t, w x) ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      ring
    rw [hmid]
    ring
  linarith

/-- If `0` minimizes the enclosing radius `R` of a compact set `K`, then `0` lies in the closure
of the convex hull of the boundary points `{x ∈ K | ‖x‖ = R}`. -/
private lemma zero_mem_closure_convexHull_boundary {K : Set (ℝ^4)} {R : ℝ}
    (hK : IsCompact K) (hR_pos : 0 < R) (hR_le : ∀ x ∈ K, ‖x‖ ≤ R)
    (hmin : ∀ z : ℝ^4, ∃ x ∈ K, R ≤ ‖x - z‖) :
    (0 : ℝ^4) ∈ closure (convexHull ℝ {x ∈ K | ‖x‖ = R}) := by
  set A : Set (ℝ^4) := {x ∈ K | ‖x‖ = R}
  by_contra h0
  obtain ⟨f, u, hfu0, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ A).closure isClosed_closure h0
  have hu_pos : 0 < u := by simpa using hfu0
  set v : ℝ^4 := (InnerProductSpace.toDual ℝ (ℝ^4)).symm f
  have hfv : ∀ x : ℝ^4, ⟪v, x⟫ = f x := by
    intro x
    change InnerProductSpace.toDual ℝ (ℝ^4) v x = f x
    simp [v]
  have hA_gt : ∀ x ∈ A, u < ⟪v, x⟫ := fun x hx => by
    rw [hfv]
    exact hfu x (subset_closure (subset_convexHull ℝ A hx))
  have hv_ne : v ≠ 0 := by
    obtain ⟨p, hpK, hpR⟩ := hmin 0
    have hpA : p ∈ A := ⟨hpK, le_antisymm (hR_le p hpK) (by simpa using hpR)⟩
    intro hv0
    have : u < 0 := by simpa [hv0] using hA_gt p hpA
    linarith
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  set F : Set (ℝ^4) := K ∩ {x : ℝ^4 | ⟪v, x⟫ ≤ u / 2}
  have hF_cpt : IsCompact F := by
    refine hK.inter_right ?_
    exact isClosed_le (continuous_const.inner continuous_id) continuous_const
  have hF_lt : ∀ x ∈ F, ‖x‖ < R := by
    intro x ⟨hxK, hxv⟩
    change ⟪v, x⟫ ≤ u / 2 at hxv
    refine lt_of_le_of_ne (hR_le x hxK) fun heq => ?_
    have hgt : u < ⟪v, x⟫ := hA_gt x ⟨hxK, heq⟩
    linarith
  have hex_r1 : ∃ r₁ : ℝ, r₁ < R ∧ ∀ x ∈ F, ‖x‖ ≤ r₁ := by
    by_cases hFne : F.Nonempty
    · obtain ⟨x₁, hx₁F, hx₁max⟩ := hF_cpt.exists_isMaxOn hFne continuous_norm.continuousOn
      exact ⟨‖x₁‖, hF_lt x₁ hx₁F, fun x hx => hx₁max hx⟩
    · refine ⟨0, hR_pos, fun x hx => (hFne ⟨x, hx⟩).elim⟩
  obtain ⟨r₁, hr₁_lt, hr₁_le⟩ := hex_r1
  set ε : ℝ := min ((R - r₁) / (2 * ‖v‖)) (u / (2 * ‖v‖ ^ 2))
  have hε_pos : 0 < ε := by
    refine lt_min (div_pos (by linarith) (by positivity)) (div_pos hu_pos (by positivity))
  have hε_v1 : ε * ‖v‖ < R - r₁ := by
    have h1 : ε ≤ (R - r₁) / (2 * ‖v‖) := min_le_left _ _
    have h2 : ε * (2 * ‖v‖) ≤ R - r₁ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have hε_v2 : ε * ‖v‖ ^ 2 < u := by
    have h1 : ε ≤ u / (2 * ‖v‖ ^ 2) := min_le_right _ _
    have h2 : ε * (2 * ‖v‖ ^ 2) ≤ u := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  obtain ⟨x, hxK, hxR⟩ := hmin (ε • v)
  by_cases hxv : ⟪v, x⟫ ≤ u / 2
  · have hxF : x ∈ F := ⟨hxK, hxv⟩
    have htri : ‖x - ε • v‖ ≤ ‖x‖ + ‖ε • v‖ := norm_sub_le x (ε • v)
    rw [norm_smul, Real.norm_of_nonneg hε_pos.le] at htri
    linarith [hr₁_le x hxF]
  · push Not at hxv
    have hsq : ‖x - ε • v‖ ^ 2 = ‖x‖ ^ 2 - 2 * ε * ⟪v, x⟫ + ε ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_sub_sq_real, inner_smul_right, real_inner_comm, norm_smul,
        Real.norm_of_nonneg hε_pos.le]
      ring
    have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := by
      nlinarith [hR_le x hxK, norm_nonneg x]
    have hlt_sq : ‖x - ε • v‖ ^ 2 < R ^ 2 := by
      nlinarith [hsq, hx_sq, hxv, hε_pos, hε_v2]
    have hge_sq : R ^ 2 ≤ ‖x - ε • v‖ ^ 2 := by
      nlinarith [hxR, hR_pos]
    linarith

/-- Jung's theorem in `ℝ^4`: the minimal enclosing radius `R` of a compact set of diameter ≤ 1
satisfies `R ^ 2 ≤ 2 / 5`. -/
private lemma jung_sq_le {K : Set (ℝ^4)} {R : ℝ}
    (hK : IsCompact K) (hR_pos : 0 < R)
    (hdiam : ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ 1)
    (hR_le : ∀ x ∈ K, ‖x‖ ≤ R)
    (hmin : ∀ z : ℝ^4, ∃ x ∈ K, R ≤ ‖x - z‖) :
    R ^ 2 ≤ 2 / 5 := by
  set A : Set (ℝ^4) := {x ∈ K | ‖x‖ = R}
  have h0 : (0 : ℝ^4) ∈ closure (convexHull ℝ A) :=
    zero_mem_closure_convexHull_boundary hK hR_pos hR_le hmin
  have heps : ∀ ε : ℝ, 0 < ε → 2 * R ^ 2 ≤ 4 / 5 + 2 * ε ^ 2 := by
    intro ε hε
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp h0 ε hε
    have hz_norm : ‖z‖ < ε := by simpa [dist_eq_norm] using hz_dist
    rw [convexHull_eq_union] at hz_mem
    simp only [Set.mem_iUnion] at hz_mem
    obtain ⟨t, htA, htind, hzt⟩ := hz_mem
    have ht_card : t.card ≤ 5 := by
      have h1 : Fintype.card t ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → ℝ^4))) + 1 :=
        htind.card_le_finrank_succ
      have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range (Subtype.val : t → ℝ^4))) ≤
          Module.finrank ℝ (ℝ^4) := Submodule.finrank_le _
      have h3 : Module.finrank ℝ (ℝ^4) = 4 := finrank_euclideanSpace_fin
      rw [Fintype.card_coe] at h1
      omega
    obtain ⟨w, hw0, hw1, hwz⟩ := Finset.mem_convexHull'.mp hzt
    set S : ℝ := ∑ x ∈ t, ∑ y ∈ t, w x * w y * ‖x - y‖ ^ 2
    have hS_eq : S = 2 * R ^ 2 - 2 * ‖z‖ ^ 2 := by
      have hterm : ∀ x ∈ t, ∀ y ∈ t,
          w x * w y * ‖x - y‖ ^ 2 =
            2 * R ^ 2 * (w x * w y) - 2 * ⟪w x • x, w y • y⟫ := by
        intro x hx y hy
        have hxA : x ∈ A := htA hx
        have hyA : y ∈ A := htA hy
        rw [norm_sub_sq_real, hxA.2, hyA.2, inner_smul_left, inner_smul_right]
        simp only [conj_trivial]
        ring
      have hS1 : S = ∑ x ∈ t, ∑ y ∈ t, (2 * R ^ 2 * (w x * w y) - 2 * ⟪w x • x, w y • y⟫) := by
        refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => hterm x hx y hy
      rw [hS1]
      simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have hpart2 : ∑ x ∈ t, ∑ y ∈ t, ⟪w x • x, w y • y⟫ = ‖z‖ ^ 2 := by
        simp_rw [← inner_sum, ← sum_inner, hwz, real_inner_self_eq_norm_sq]
      rw [hpart2]
      simp_rw [hw1, mul_one]
      rw [hw1]
      ring
    have hS_le : S ≤ 1 - ∑ x ∈ t, w x ^ 2 := by
      have hle_sum : S ≤ ∑ x ∈ t, ∑ y ∈ t, (if x = y then (0 : ℝ) else w x * w y) := by
        refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
        split_ifs with hxy
        · subst hxy; simp
        · have hxy_sq : ‖x - y‖ ^ 2 ≤ 1 := by
            have h1 : ‖x - y‖ ≤ 1 := hdiam x (htA hx).1 y (htA hy).1
            nlinarith [norm_nonneg (x - y)]
          have hwxy : 0 ≤ w x * w y := mul_nonneg (hw0 x hx) (hw0 y hy)
          nlinarith
      have hcalc : ∑ x ∈ t, ∑ y ∈ t, (if x = y then (0 : ℝ) else w x * w y) =
          1 - ∑ x ∈ t, w x ^ 2 := by
        have hrow : ∀ x ∈ t, ∑ y ∈ t, (if x = y then (0 : ℝ) else w x * w y) =
            (∑ y ∈ t, w x * w y) - w x ^ 2 := by
          intro x hx
          have : ∑ y ∈ t, (if x = y then (0 : ℝ) else w x * w y) + w x ^ 2 =
              ∑ y ∈ t, w x * w y := by
            rw [← Finset.sum_erase_add t (fun y => w x * w y) hx]
            have h1 : ∑ y ∈ t, (if x = y then (0 : ℝ) else w x * w y) =
                ∑ y ∈ t.erase x, w x * w y := by
              rw [← Finset.sum_erase_add _ _ hx]
              simp only [↓reduceIte, add_zero]
              refine Finset.sum_congr rfl fun y hy => ?_
              rw [ite_eq_right (Finset.ne_of_mem_erase hy).symm]
            rw [h1, sq]
          linarith
        rw [Finset.sum_congr rfl hrow, Finset.sum_sub_distrib]
        have hpart1 : ∑ x ∈ t, ∑ y ∈ t, w x * w y = 1 := by
          simp_rw [← Finset.mul_sum, hw1, mul_one]
          exact hw1
        rw [hpart1]
      linarith
    have hcs : 1 ≤ 5 * ∑ x ∈ t, w x ^ 2 := by
      have h1 := sq_sum_le_card_mul_sum_sq t w
      rw [hw1, one_pow] at h1
      have hcard_le : (t.card : ℝ) ≤ 5 := by exact_mod_cast ht_card
      have hsq_nn : 0 ≤ ∑ x ∈ t, w x ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hz_sq : ‖z‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg z]
    linarith
  by_contra hgt
  push Not at hgt
  set ε : ℝ := min 1 ((R ^ 2 - 2 / 5) / 2)
  have hε_pos : 0 < ε := lt_min one_pos (by linarith)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ (R ^ 2 - 2 / 5) / 2 := min_le_right _ _
  have hε_sq : ε ^ 2 ≤ (R ^ 2 - 2 / 5) / 2 := by nlinarith
  have hbound := heps ε hε_pos
  linarith

/-- Extending a unit vector `u ∈ ℝ^4` to an orthonormal basis with `b 3 = u`. -/
private lemma exists_orthonormalBasis_last {u : ℝ^4} (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin 4) ℝ (ℝ^4), b 3 = u := by
  have hcard : Module.finrank ℝ (ℝ^4) = Fintype.card (Fin 4) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  have hortho : Orthonormal ℝ (({3} : Set (Fin 4)).domRestrict (fun _ : Fin 4 => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 3 := i.2
    have hj : j.1 = 3 := j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [Set.domRestrict, hu]
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
  exact ⟨b, hb 3 rfl⟩

/-- Explicit coordinate formula for `‖x‖ ^ 2` in `ℝ^4`. -/
private lemma norm_sq_eq_coords (x : ℝ^4) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + x.ofLp 3 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simp [Fin.sum_univ_four]

/-- Explicit coordinate formula for `‖x - y‖ ^ 2` in `ℝ^4`. -/
private lemma norm_sub_sq_eq_coords (x y : ℝ^4) :
    ‖x - y‖ ^ 2 =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 +
      (x.ofLp 2 - y.ofLp 2) ^ 2 + (x.ofLp 3 - y.ofLp 3) ^ 2 := by
  rw [norm_sq_eq_coords]
  rfl

/-- Lassak's 9 pieces for a normalized set `K' ⊆ ℝ^4` enclosed in `B(0, R)` containing
`(0, 0, 0, R)`. -/
private def lassakPiece (K' : Set (ℝ^4)) (R : ℝ) (i : Fin 9) : Set (ℝ^4) :=
  if i.val < 8 then
    let s0 : ℝ := if i.val % 2 = 0 then 1 else -1
    let s1 : ℝ := if (i.val / 2) % 2 = 0 then 1 else -1
    let s2 : ℝ := if (i.val / 4) % 2 = 0 then 1 else -1
    {x ∈ K' |
      x.ofLp 3 ≤ (4 / 5 : ℝ) * R ∧
      0 ≤ s0 * x.ofLp 0 ∧ 0 ≤ s1 * x.ofLp 1 ∧ 0 ≤ s2 * x.ofLp 2}
  else
    {x ∈ K' | (4 / 5 : ℝ) * R ≤ x.ofLp 3}

/-- The 9 Lassak pieces cover `K'`. -/
private lemma subset_iUnion_lassakPiece (K' : Set (ℝ^4)) (R : ℝ) :
    K' ⊆ ⋃ i : Fin 9, lassakPiece K' R i := by
  intro x hx
  by_cases h3 : (4 / 5 : ℝ) * R ≤ x.ofLp 3
  · refine Set.mem_iUnion.mpr ⟨⟨8, by omega⟩, ?_⟩
    simp [lassakPiece, hx, h3]
  · push Not at h3
    let b0 : ℕ := if 0 ≤ x.ofLp 0 then 0 else 1
    let b1 : ℕ := if 0 ≤ x.ofLp 1 then 0 else 1
    let b2 : ℕ := if 0 ≤ x.ofLp 2 then 0 else 1
    have hb0 : b0 ≤ 1 := by dsimp [b0]; split_ifs <;> omega
    have hb1 : b1 ≤ 1 := by dsimp [b1]; split_ifs <;> omega
    have hb2 : b2 ≤ 1 := by dsimp [b2]; split_ifs <;> omega
    let idx : Fin 9 := ⟨b0 + 2 * b1 + 4 * b2, by omega⟩
    refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
    have hlt : idx.val < 8 := by dsimp [idx]; omega
    have hm0 : idx.val % 2 = b0 := by dsimp [idx]; omega
    have hm1 : (idx.val / 2) % 2 = b1 := by dsimp [idx]; omega
    have hm2 : (idx.val / 4) % 2 = b2 := by dsimp [idx]; omega
    simp only [lassakPiece, hlt, ↓reduceIte, hm0, hm1, hm2, Set.mem_ofPred_eq]
    have hsign : ∀ t : ℝ, 0 ≤ (if (if 0 ≤ t then (0 : ℕ) else 1) = 0 then (1 : ℝ) else -1) * t := by
      intro t
      by_cases ht : 0 ≤ t
      · simp [ht]
      · simp only [ht, ↓reduceIte, one_ne_zero]
        linarith
    exact ⟨hx, h3.le, hsign _, hsign _, hsign _⟩

/-- Every pair of points in a single Lassak piece satisfies `‖x - y‖ ^ 2 ≤ 24 / 25`. -/
private lemma lassakPiece_norm_sub_sq_le {K' : Set (ℝ^4)} {R : ℝ}
    (hR_pos : 0 < R) (hR_sq : R ^ 2 ≤ 2 / 5)
    (hR_le : ∀ x ∈ K', ‖x‖ ≤ R)
    (hdiam : ∀ x ∈ K', ∀ y ∈ K', ‖x - y‖ ≤ 1)
    (hp_mem : R • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ K')
    (i : Fin 9) {x y : ℝ^4}
    (hx : x ∈ lassakPiece K' R i) (hy : y ∈ lassakPiece K' R i) :
    ‖x - y‖ ^ 2 ≤ 24 / 25 := by
  set p' : ℝ^4 := R • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)
  have hp_coords : p'.ofLp 0 = 0 ∧ p'.ofLp 1 = 0 ∧ p'.ofLp 2 = 0 ∧ p'.ofLp 3 = R := by
    simp [p']
  have hnorm_bound : ∀ z ∈ K',
      z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 + z.ofLp 2 ^ 2 + z.ofLp 3 ^ 2 ≤ R ^ 2 := by
    intro z hz
    rw [← norm_sq_eq_coords]
    nlinarith [hR_le z hz, norm_nonneg z]
  have hp_bound : ∀ z ∈ K',
      z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 + z.ofLp 2 ^ 2 + z.ofLp 3 ^ 2 - 2 * R * z.ofLp 3 ≤ 1 - R ^ 2 := by
    intro z hz
    have h1 : ‖z - p'‖ ≤ 1 := hdiam z hz p' hp_mem
    have h2 : ‖z - p'‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (z - p')]
    rw [norm_sub_sq_eq_coords, hp_coords.1, hp_coords.2.1, hp_coords.2.2.1, hp_coords.2.2.2] at h2
    linarith
  set x0 := x.ofLp 0; set x1 := x.ofLp 1; set x2 := x.ofLp 2; set x3 := x.ofLp 3
  set y0 := y.ofLp 0; set y1 := y.ofLp 1; set y2 := y.ofLp 2; set y3 := y.ofLp 3
  by_cases hi : i.val < 8
  · simp only [lassakPiece, hi, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
    rcases hx with ⟨hxK, hx3, hx0, hx1, hx2⟩
    rcases hy with ⟨hyK, hy3, hy0, hy1, hy2⟩
    have hprod_nonneg : ∀ (c : Prop) [Decidable c] (a b : ℝ),
        0 ≤ (if c then (1 : ℝ) else -1) * a →
        0 ≤ (if c then (1 : ℝ) else -1) * b → 0 ≤ a * b := by
      intro c _ a b ha hb
      split_ifs at ha hb <;> nlinarith
    have hxy0 : 0 ≤ x0 * y0 := hprod_nonneg _ _ _ hx0 hy0
    have hxy1 : 0 ≤ x1 * y1 := hprod_nonneg _ _ _ hx1 hy1
    have hxy2 : 0 ≤ x2 * y2 := hprod_nonneg _ _ _ hx2 hy2
    have hnx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ R ^ 2 := hnorm_bound x hxK
    have hny : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ R ^ 2 := hnorm_bound y hyK
    have hpx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 - 2 * R * x3 ≤ 1 - R ^ 2 := hp_bound x hxK
    have hpy : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 - 2 * R * y3 ≤ 1 - R ^ 2 := hp_bound y hyK
    have hexp : ‖x - y‖ ^ 2 =
        (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) + (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
          2 * (x0 * y0) - 2 * (x1 * y1) - 2 * (x2 * y2) - 2 * (x3 * y3) := by
      rw [norm_sub_sq_eq_coords]; ring
    by_cases hxy3 : 0 ≤ x3 * y3
    · linarith
    · push Not at hxy3
      by_cases hx3_pos : 0 < x3
      · have hy3_neg : y3 < 0 := by
          by_contra h
          push Not at h
          linarith [mul_nonneg hx3_pos.le h]
        have hcross : 0 ≤ (4 / 5 * R - x3) * (-y3) :=
          mul_nonneg (by linarith) (by linarith)
        have hcross_eq : (4 / 5 * R - x3) * (-y3) = x3 * y3 - 4 / 5 * R * y3 := by ring
        linarith
      · push Not at hx3_pos
        have hx3_neg : x3 < 0 := lt_of_le_of_ne hx3_pos (fun h => by rw [h, zero_mul] at hxy3; linarith)
        have hy3_pos : 0 < y3 := by
          by_contra h
          push Not at h
          linarith [mul_nonneg (neg_nonneg.mpr hx3_neg.le) (neg_nonneg.mpr h)]
        have hcross : 0 ≤ (4 / 5 * R - y3) * (-x3) :=
          mul_nonneg (by linarith) (by linarith)
        have hcross_eq : (4 / 5 * R - y3) * (-x3) = x3 * y3 - 4 / 5 * R * x3 := by ring
        linarith
  · simp only [lassakPiece, hi, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
    rcases hx with ⟨hxK, hx3⟩
    rcases hy with ⟨hyK, hy3⟩
    have hnx : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ R ^ 2 := hnorm_bound x hxK
    have hny : y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2 ≤ R ^ 2 := hnorm_bound y hyK
    have hrx : 0 ≤ R * (x3 - 4 / 5 * R) := mul_nonneg hR_pos.le (by linarith)
    have hry : 0 ≤ R * (y3 - 4 / 5 * R) := mul_nonneg hR_pos.le (by linarith)
    have hsq0 : 0 ≤ (x0 + y0) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (x1 + y1) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (x2 + y2) ^ 2 := sq_nonneg _
    have hsq3 : 0 ≤ ((x3 - 4 / 5 * R) + (y3 - 4 / 5 * R)) ^ 2 := sq_nonneg _
    have hexp : ‖x - y‖ ^ 2 + (x0 + y0) ^ 2 + (x1 + y1) ^ 2 + (x2 + y2) ^ 2 +
        ((x3 - 4 / 5 * R) + (y3 - 4 / 5 * R)) ^ 2 =
        2 * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2) + 2 * (y0 ^ 2 + y1 ^ 2 + y2 ^ 2 + y3 ^ 2) -
          16 / 5 * (R * (x3 - 4 / 5 * R)) - 16 / 5 * (R * (y3 - 4 / 5 * R)) - 64 / 25 * R ^ 2 := by
      rw [norm_sub_sq_eq_coords]; ring
    linarith

/-- Every compact set `K ⊆ ℝ^4` with `ediam K = 1` admits a 9-part Borsuk cover. -/
private lemma hasBorsukCover_nine_of_compact_ediam_one {K : Set (ℝ^4)}
    (hK : IsCompact K) (hne : K.Nonempty) (hediam : ediam K = 1) :
    Borsuk.HasBorsukCover 9 K := by
  have hdiam : ∀ x ∈ K, ∀ y ∈ K, dist x y ≤ 1 := by
    intro x hx y hy
    have h1 : edist x y ≤ 1 := hediam ▸ Metric.edist_le_ediam_of_mem hx hy
    rw [edist_dist, ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h1
  obtain ⟨c, hc_min⟩ := exists_min_enclosing_center hK hne hdiam
  set R : ℝ := maxDist K c
  set K₀ : Set (ℝ^4) := (fun x : ℝ^4 => x - c) '' K
  have hiso_sub : Isometry (fun x : ℝ^4 => x - c) :=
    Isometry.of_dist_eq fun x y => by simp [dist_eq_norm]
  rw [← Borsuk.HasBorsukCover.isometry_image_iff hiso_sub]
  have hK₀_cpt : IsCompact K₀ := hK.image hiso_sub.continuous
  have hK₀_ediam : ediam K₀ = 1 := by rw [hiso_sub.ediam_image, hediam]
  have hK₀_diam : ∀ x ∈ K₀, ∀ y ∈ K₀, ‖x - y‖ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa [dist_eq_norm, sub_sub_sub_cancel_right] using hdiam x hx y hy
  have hK₀_le : ∀ x ∈ K₀, ‖x‖ ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [dist_eq_norm] using (exists_maxDist_eq hK hne c).2 x hx
  have hK₀_min : ∀ z : ℝ^4, ∃ x ∈ K₀, R ≤ ‖x - z‖ := by
    intro z
    obtain ⟨⟨x, hxK, hxz⟩, _⟩ := exists_maxDist_eq hK hne (z + c)
    refine ⟨x - c, ⟨x, hxK, rfl⟩, ?_⟩
    have hle : R ≤ maxDist K (z + c) := hc_min (z + c)
    have hdist : ‖x - c - z‖ = dist x (z + c) := by
      rw [dist_eq_norm]
      congr 1
      abel
    linarith
  have hR_pos : 0 < R := by
    by_contra hR_le0
    push Not at hR_le0
    have hle_zero : ∀ x ∈ K₀, ∀ y ∈ K₀, dist x y ≤ 0 := by
      intro x hx y hy
      have hx0 : ‖x‖ ≤ 0 := le_trans (hK₀_le x hx) hR_le0
      have hy0 : ‖y‖ ≤ 0 := le_trans (hK₀_le y hy) hR_le0
      rw [dist_eq_norm]
      linarith [norm_sub_le x y]
    have h1 : ediam K₀ ≤ ENNReal.ofReal 0 := Metric.ediam_le_of_forall_dist_le hle_zero
    rw [hK₀_ediam, ENNReal.ofReal_zero] at h1
    exact absurd h1 (by simp)
  have hR_sq : R ^ 2 ≤ 2 / 5 := jung_sq_le hK₀_cpt hR_pos hK₀_diam hK₀_le hK₀_min
  obtain ⟨p, hpK₀, hpR⟩ := hK₀_min 0
  have hp_norm : ‖p‖ = R := le_antisymm (hK₀_le p hpK₀) (by simpa using hpR)
  set u : ℝ^4 := R⁻¹ • p
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR_pos.le), hp_norm,
      inv_mul_cancel₀ hR_pos.ne']
  obtain ⟨b, hb3⟩ := exists_orthonormalBasis_last hu_norm
  set e : ℝ^4 ≃ₗᵢ[ℝ] ℝ^4 := b.repr
  rw [← Borsuk.HasBorsukCover.isometry_image_iff e.isometry]
  set K' : Set (ℝ^4) := e '' K₀
  have hK'_ediam : ediam K' = 1 := by rw [e.isometry.ediam_image, hK₀_ediam]
  have hK'_le : ∀ x ∈ K', ‖x‖ ≤ R := by
    rintro _ ⟨x, hx, rfl⟩
    rw [e.norm_map]
    exact hK₀_le x hx
  have hK'_diam : ∀ x ∈ K', ∀ y ∈ K', ‖x - y‖ ≤ 1 := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← map_sub, e.norm_map]
    exact hK₀_diam x hx y hy
  have hp'_mem : R • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈ K' := by
    refine ⟨p, hpK₀, ?_⟩
    have hp_eq : p = R • b 3 := by
      rw [hb3, smul_smul, mul_inv_cancel₀ hR_pos.ne', one_smul]
    rw [hp_eq, map_smul, OrthonormalBasis.repr_self]
  refine ⟨lassakPiece K' R, subset_iUnion_lassakPiece K' R, fun i => ?_⟩
  have hdist_le : ∀ x ∈ lassakPiece K' R i, ∀ y ∈ lassakPiece K' R i,
      dist x y ≤ Real.sqrt (24 / 25) := by
    intro x hx y hy
    rw [dist_eq_norm]
    exact Real.le_sqrt_of_sq_le
      (lassakPiece_norm_sub_sq_le hR_pos hR_sq hK'_le hK'_diam hp'_mem i hx hy)
  have hediam_le : ediam (lassakPiece K' R i) ≤ ENNReal.ofReal (Real.sqrt (24 / 25)) :=
    Metric.ediam_le_of_forall_dist_le hdist_le
  have hlt : ENNReal.ofReal (Real.sqrt (24 / 25)) < 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr ?_
    rw [Real.sqrt_lt' zero_lt_one]
    norm_num
  exact lt_of_le_of_lt hediam_le (hK'_ediam.symm ▸ hlt)

end LassakFour

/-- Every bounded nontrivial subset of `ℝ^4` can be covered by 9 sets of strictly smaller diameter. -/
theorem LassakFour.borsuk_four_nine_parts (s : Set (ℝ^4)) (hs : IsBounded s)
    (hs' : s.Nontrivial) : Borsuk.HasBorsukCover 9 s := by
  have hediam_ne_top : ediam s ≠ ⊤ := hs.ediam_ne_top
  have hediam_pos : 0 < ediam s := Metric.ediam_pos_iff.mpr hs'
  set d : ℝ := (ediam s).toReal
  have hd_pos : 0 < d := ENNReal.toReal_pos hediam_pos.ne' hediam_ne_top
  have hd_eq : ENNReal.ofReal d = ediam s := ENNReal.ofReal_toReal hediam_ne_top
  apply LassakFour.hasBorsukCover_of_smul hd_pos
  set s₁ : Set (ℝ^4) := (fun x : ℝ^4 => d⁻¹ • x) '' s
  have hs₁_ediam : ediam s₁ = 1 := by
    rw [LassakFour.ediam_smul_image (inv_pos.mpr hd_pos), ← hd_eq,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne',
      ENNReal.ofReal_one]
  set K : Set (ℝ^4) := closure s₁
  have hK_ediam : ediam K = 1 := by rw [Metric.ediam_closure, hs₁_ediam]
  have hK_bdd : IsBounded K := isBounded_iff_ediam_ne_top.mpr (by rw [hK_ediam]; exact ENNReal.one_ne_top)
  have hK_cpt : IsCompact K := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure, hK_bdd⟩
  have hK_ne : K.Nonempty := (hs'.nonempty.image _).closure
  exact LassakFour.hasBorsukCover_of_subset_of_ediam_eq subset_closure
    (by rw [hs₁_ediam, hK_ediam])
    (LassakFour.hasBorsukCover_nine_of_compact_ediam_one hK_cpt hK_ne hK_ediam)
