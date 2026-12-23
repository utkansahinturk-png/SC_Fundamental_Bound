/-
Copyright (c) 2026 Utkan Sahinturk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Utkan Sahinturk
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Variational Bathtub Integral Bounds for Supercapacitor Energy Density (v0.3)

Machine-verified proof that for any continuous differential capacitance profile `C(u)` on `[0, V]`
satisfying `0 ≤ C(u) ≤ C_max` with stored charge `Q = ∫ u in 0..V, C u`, the stored energy
`E = ∫ u in 0..V, u * C u` satisfies the sharp two-sided Bathtub bounds:

  Q^2 / (2 * C_max)  ≤  E  ≤  Q * V - Q^2 / (2 * C_max)

Consequently, concentrating electronic DOS near the PZC (`u = 0`) achieves the *minimum* possible
energy for a fixed charge budget `Q`, whereas shifting DOS toward the upper voltage edge yields
an enhancement factor of `2 * C_max * V / Q - 1`.
-/

open MeasureTheory intervalIntegral

namespace SCBound

/-- Helper integral: exact value of `∫ u in a..b, (u - c) * C_max`. -/
private lemma integral_linear_const (a b c C_max : ℝ) :
    ∫ u in a..b, (u - c) * C_max =
      C_max * ((b ^ 2 - a ^ 2) / 2 - c * (b - a)) := by
  let F : ℝ → ℝ := fun u => C_max * (u * u / 2 - c * u)
  have hderiv : ∀ u ∈ Set.uIcc a b, HasDerivAt F ((u - c) * C_max) u := by
    intro u _
    have h1 := ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const 2
    have h2 := (hasDerivAt_id u).const_mul c
    have h3 := (h1.sub h2).const_mul C_max
    simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at h3
    have hEq : C_max * ((1 * u + u * 1) / 2 - c * 1) = (u - c) * C_max := by ring
    rwa [hEq] at h3
  have hint : IntervalIntegrable (fun u : ℝ => (u - c) * C_max) volume a b :=
    ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  ring

/-- Theorem 7 (Bathtub Upper Bound): For any continuous `C(u) ∈ [0, C_max]` on `[0, V]`,
stored energy is bounded above by `Q * V - Q^2 / (2 * C_max)`. -/
theorem bathtub_energy_upper_bound
    {C : ℝ → ℝ} {V C_max : ℝ}
    (hV : 0 ≤ V) (hCmax : 0 < C_max)
    (hCont : ContinuousOn C (Set.Icc 0 V))
    (hBounds : ∀ u ∈ Set.Icc 0 V, 0 ≤ C u ∧ C u ≤ C_max) :
    ∫ u in (0 : ℝ)..V, u * C u ≤
      (∫ u in (0 : ℝ)..V, C u) * V - (∫ u in (0 : ℝ)..V, C u) ^ 2 / (2 * C_max) := by
  set Q : ℝ := ∫ u in (0 : ℝ)..V, C u
  have hC_int : IntervalIntegrable C volume 0 V := hCont.intervalIntegrable_of_Icc hV
  have h0_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 V :=
    continuous_const.intervalIntegrable 0 V
  have hM_int : IntervalIntegrable (fun _ : ℝ => C_max) volume 0 V :=
    continuous_const.intervalIntegrable 0 V
  have hQ_nonneg : 0 ≤ Q := by
    have := intervalIntegral.integral_mono_on hV h0_int hC_int (fun u hu => (hBounds u hu).1)
    simpa [Q] using this
  have hQ_le : Q ≤ C_max * V := by
    have := intervalIntegral.integral_mono_on hV hC_int hM_int (fun u hu => (hBounds u hu).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  set a : ℝ := V - Q / C_max
  have ha0 : 0 ≤ a := by
    have : Q / C_max ≤ V := (div_le_iff₀ hCmax).mpr (by linarith)
    linarith
  have haV : a ≤ V := by
    have : 0 ≤ Q / C_max := div_nonneg hQ_nonneg (le_of_lt hCmax)
    linarith
  have hIcc_left : Set.Icc 0 a ⊆ Set.Icc 0 V := Set.Icc_subset_Icc_right haV
  have hIcc_right : Set.Icc a V ⊆ Set.Icc 0 V := Set.Icc_subset_Icc_left ha0
  have hCont_g : ContinuousOn (fun u => (u - a) * C u) (Set.Icc 0 V) :=
    ((continuous_id.sub continuous_const).continuousOn).mul hCont
  have hg_left : IntervalIntegrable (fun u => (u - a) * C u) volume 0 a :=
    (hCont_g.mono hIcc_left).intervalIntegrable_of_Icc ha0
  have hg_right : IntervalIntegrable (fun u => (u - a) * C u) volume a V :=
    (hCont_g.mono hIcc_right).intervalIntegrable_of_Icc haV
  have hSplit :
      ∫ u in (0 : ℝ)..V, (u - a) * C u =
        (∫ u in (0 : ℝ)..a, (u - a) * C u) + (∫ u in a..V, (u - a) * C u) :=
    (intervalIntegral.integral_add_adjacent_intervals hg_left hg_right).symm
  have hInt_uC : IntervalIntegrable (fun u => u * C u) volume 0 V :=
    (continuous_id.continuousOn.mul hCont).intervalIntegrable_of_Icc hV
  have hInt_aC : IntervalIntegrable (fun u => a * C u) volume 0 V :=
    hC_int.const_mul a
  have hExpand :
      ∫ u in (0 : ℝ)..V, (u - a) * C u = (∫ u in (0 : ℝ)..V, u * C u) - a * Q := by
    have heq : (fun u => (u - a) * C u) = (fun u => u * C u - a * C u) := by ext u; ring
    rw [heq, intervalIntegral.integral_sub hInt_uC hInt_aC, intervalIntegral.integral_const_mul]
  have hLeft : ∫ u in (0 : ℝ)..a, (u - a) * C u ≤ 0 := by
    have h0a : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 a :=
      continuous_const.intervalIntegrable 0 a
    have hmono := intervalIntegral.integral_mono_on ha0 hg_left h0a (fun u hu => by
      have hCu : 0 ≤ C u := (hBounds u (hIcc_left hu)).1
      have hua : u - a ≤ 0 := sub_nonpos.mpr hu.2
      nlinarith)
    simpa using hmono
  have hRight : ∫ u in a..V, (u - a) * C u ≤ C_max * (V - a) ^ 2 / 2 := by
    have hLin : IntervalIntegrable (fun u => (u - a) * C_max) volume a V :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a V
    have hmono := intervalIntegral.integral_mono_on haV hg_right hLin (fun u hu => by
      have hCu : C u ≤ C_max := (hBounds u (hIcc_right hu)).2
      have hua : 0 ≤ u - a := sub_nonneg.mpr hu.1
      nlinarith)
    rw [integral_linear_const] at hmono
    have hAlg : C_max * ((V ^ 2 - a ^ 2) / 2 - a * (V - a)) = C_max * (V - a) ^ 2 / 2 := by ring
    rw [hAlg] at hmono
    exact hmono
  have hFinalAlg : a * Q + C_max * (V - a) ^ 2 / 2 = Q * V - Q ^ 2 / (2 * C_max) := by
    have ha_def : a = V - Q / C_max := rfl
    rw [ha_def]
    have hne : C_max ≠ 0 := ne_of_gt hCmax
    field_simp
    ring
  linarith

/-- Theorem 8 (Bathtub Lower Bound): For any continuous `C(u) ∈ [0, C_max]` on `[0, V]`,
stored energy is bounded below by `Q^2 / (2 * C_max)`, attained when all DOS is piled at PZC. -/
theorem bathtub_energy_lower_bound
    {C : ℝ → ℝ} {V C_max : ℝ}
    (hV : 0 ≤ V) (hCmax : 0 < C_max)
    (hCont : ContinuousOn C (Set.Icc 0 V))
    (hBounds : ∀ u ∈ Set.Icc 0 V, 0 ≤ C u ∧ C u ≤ C_max) :
    (∫ u in (0 : ℝ)..V, C u) ^ 2 / (2 * C_max) ≤ ∫ u in (0 : ℝ)..V, u * C u := by
  set Q : ℝ := ∫ u in (0 : ℝ)..V, C u
  have hC_int : IntervalIntegrable C volume 0 V := hCont.intervalIntegrable_of_Icc hV
  have h0_int : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 V :=
    continuous_const.intervalIntegrable 0 V
  have hM_int : IntervalIntegrable (fun _ : ℝ => C_max) volume 0 V :=
    continuous_const.intervalIntegrable 0 V
  have hQ_nonneg : 0 ≤ Q := by
    have := intervalIntegral.integral_mono_on hV h0_int hC_int (fun u hu => (hBounds u hu).1)
    simpa [Q] using this
  have hQ_le : Q ≤ C_max * V := by
    have := intervalIntegral.integral_mono_on hV hC_int hM_int (fun u hu => (hBounds u hu).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  set b : ℝ := Q / C_max
  have hb0 : 0 ≤ b := div_nonneg hQ_nonneg (le_of_lt hCmax)
  have hbV : b ≤ V := (div_le_iff₀ hCmax).mpr (by linarith)
  have hIcc_left : Set.Icc 0 b ⊆ Set.Icc 0 V := Set.Icc_subset_Icc_right hbV
  have hIcc_right : Set.Icc b V ⊆ Set.Icc 0 V := Set.Icc_subset_Icc_left hb0
  have hCont_h : ContinuousOn (fun u => (u - b) * C u) (Set.Icc 0 V) :=
    ((continuous_id.sub continuous_const).continuousOn).mul hCont
  have hh_left : IntervalIntegrable (fun u => (u - b) * C u) volume 0 b :=
    (hCont_h.mono hIcc_left).intervalIntegrable_of_Icc hb0
  have hh_right : IntervalIntegrable (fun u => (u - b) * C u) volume b V :=
    (hCont_h.mono hIcc_right).intervalIntegrable_of_Icc hbV
  have hSplit :
      ∫ u in (0 : ℝ)..V, (u - b) * C u =
        (∫ u in (0 : ℝ)..b, (u - b) * C u) + (∫ u in b..V, (u - b) * C u) :=
    (intervalIntegral.integral_add_adjacent_intervals hh_left hh_right).symm
  have hInt_uC : IntervalIntegrable (fun u => u * C u) volume 0 V :=
    (continuous_id.continuousOn.mul hCont).intervalIntegrable_of_Icc hV
  have hInt_bC : IntervalIntegrable (fun u => b * C u) volume 0 V :=
    hC_int.const_mul b
  have hExpand :
      ∫ u in (0 : ℝ)..V, (u - b) * C u = (∫ u in (0 : ℝ)..V, u * C u) - b * Q := by
    have heq : (fun u => (u - b) * C u) = (fun u => u * C u - b * C u) := by ext u; ring
    rw [heq, intervalIntegral.integral_sub hInt_uC hInt_bC, intervalIntegral.integral_const_mul]
  have hLeft : -(C_max * b ^ 2 / 2) ≤ ∫ u in (0 : ℝ)..b, (u - b) * C u := by
    have hLin : IntervalIntegrable (fun u => (u - b) * C_max) volume 0 b :=
      ((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable 0 b
    have hmono := intervalIntegral.integral_mono_on hb0 hLin hh_left (fun u hu => by
      have hCu : C u ≤ C_max := (hBounds u (hIcc_left hu)).2
      have hub : u - b ≤ 0 := sub_nonpos.mpr hu.2
      nlinarith)
    rw [integral_linear_const] at hmono
    have hAlg : C_max * ((b ^ 2 - 0 ^ 2) / 2 - b * (b - 0)) = -(C_max * b ^ 2 / 2) := by ring
    rw [hAlg] at hmono
    exact hmono
  have hRight : 0 ≤ ∫ u in b..V, (u - b) * C u := by
    have h0b : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume b V :=
      continuous_const.intervalIntegrable b V
    have hmono := intervalIntegral.integral_mono_on hbV h0b hh_right (fun u hu => by
      have hCu : 0 ≤ C u := (hBounds u (hIcc_right hu)).1
      have hub : 0 ≤ u - b := sub_nonneg.mpr hu.1
      nlinarith)
    simpa using hmono
  have hFinalAlg : b * Q - C_max * b ^ 2 / 2 = Q ^ 2 / (2 * C_max) := by
    have hb_def : b = Q / C_max := rfl
    rw [hb_def]
    have hne : C_max ≠ 0 := ne_of_gt hCmax
    field_simp
    ring
  linarith

/-- Theorem 9 (DOS-Shaping Enhancement Ratio): Shifting a fixed charge budget `Q` from the PZC
to the voltage edge multiplies stored energy by `2 * C_max * V / Q - 1`. -/
theorem bathtub_gain_ratio {Q V C_max : ℝ} (hQ : 0 < Q) (hCmax : 0 < C_max) :
    (Q * V - Q ^ 2 / (2 * C_max)) / (Q ^ 2 / (2 * C_max)) =
      2 * C_max * V / Q - 1 := by
  have hQ_ne : Q ≠ 0 := ne_of_gt hQ
  have hC_ne : C_max ≠ 0 := ne_of_gt hCmax
  field_simp

end SCBound
