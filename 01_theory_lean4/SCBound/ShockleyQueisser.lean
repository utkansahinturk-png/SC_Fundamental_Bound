/-
Copyright (c) 2026 Utkan Sahinturk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Utkan Sahinturk
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import SCBound.ToyModel

/-!
# Shockley–Queisser Fundamental Bound for Supercapacitors (v0.2)

Machine-verified proof of the global maximum and strict uniqueness of the optimal quantum
capacitance `C_Q_star` under the Marcus–Gerischer / Butler–Volmer kinetic stability trade-off:
`V_safe(C_Q) = V0 - beta * log (C_Q / C_ref)`.
-/

namespace SCBound

/-- Kinetically limited safe electrode potential window under Marcus–Gerischer / Tafel decay. -/
noncomputable def V_safe (V0 beta C_ref C_Q : ℝ) : ℝ :=
  V0 - beta * Real.log (C_Q / C_ref)

/-- Areal energy density of an electrode coupled to a double-layer capacitance `C_H`. -/
noncomputable def E_sq (C_H V0 beta C_ref C_Q : ℝ) : ℝ :=
  (1 / 2) * C_tot C_Q C_H * (V_safe V0 beta C_ref C_Q) ^ 2

/-- Theorem 4 (Closed-Form Optimum): At the Lambert-W critical point
`V_safe(C_Q_star) = 2 * beta * (1 + C_Q_star / C_H)`, the peak energy density satisfies
`E_sq = 2 * C_H * beta^2 * x_star * (1 + x_star)` where `x_star = C_Q_star / C_H`. -/
theorem shockley_queisser_closed_form
    {C_H V0 beta C_ref C_Q_star : ℝ}
    (hH : 0 < C_H) (hQs : 0 < C_Q_star)
    (hOpt : V_safe V0 beta C_ref C_Q_star = 2 * beta * (1 + C_Q_star / C_H)) :
    E_sq C_H V0 beta C_ref C_Q_star =
      2 * C_H * beta ^ 2 * (C_Q_star / C_H) * (1 + C_Q_star / C_H) := by
  unfold E_sq C_tot
  rw [hOpt]
  have hH_ne : C_H ≠ 0 := ne_of_gt hH
  have hSum_ne : C_Q_star + C_H ≠ 0 := by positivity
  field_simp
  ring

/-- Theorem 5 (Global Upper Bound): For every positive `C_Q` within the safe operating regime
(`V_safe ≥ 0`), the areal energy density cannot exceed the Shockley–Queisser peak at `C_Q_star`. -/
theorem shockley_queisser_global_bound
    {C_H V0 beta C_ref C_Q C_Q_star : ℝ}
    (hH : 0 < C_H) (hRef : 0 < C_ref) (hBeta : 0 < beta)
    (hQ : 0 < C_Q) (hQs : 0 < C_Q_star)
    (hOpt : V_safe V0 beta C_ref C_Q_star = 2 * beta * (1 + C_Q_star / C_H))
    (hV_nonneg : 0 ≤ V_safe V0 beta C_ref C_Q) :
    E_sq C_H V0 beta C_ref C_Q ≤ E_sq C_H V0 beta C_ref C_Q_star := by
  let x_star : ℝ := C_Q_star / C_H
  let r : ℝ := C_Q / C_Q_star
  let s : ℝ := Real.sqrt r
  have hx_star : 0 < x_star := div_pos hQs hH
  have hr : 0 < r := div_pos hQ hQs
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hs2 : s ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
  have hH_ne : C_H ≠ 0 := ne_of_gt hH
  have hQs_ne : C_Q_star ≠ 0 := ne_of_gt hQs
  have hRef_ne : C_ref ≠ 0 := ne_of_gt hRef
  have hmul : C_Q / C_ref = r * (C_Q_star / C_ref) := by
    dsimp [r]
    field_simp
  have hlog_mul : Real.log (C_Q / C_ref) = Real.log r + Real.log (C_Q_star / C_ref) := by
    rw [hmul, Real.log_mul (ne_of_gt hr) (ne_of_gt (div_pos hQs hRef))]
  have hlog_r : Real.log r = 2 * Real.log s := by
    rw [← hs2, Real.log_pow]
    push_cast
    rfl
  have hlog_bound : -Real.log s ≤ s⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  have hV_diff : V_safe V0 beta C_ref C_Q =
      V_safe V0 beta C_ref C_Q_star - beta * (2 * Real.log s) := by
    unfold V_safe
    rw [hlog_mul, hlog_r]
    ring
  have hV_upper : V_safe V0 beta C_ref C_Q ≤ 2 * beta * (x_star + s⁻¹) := by
    rw [hV_diff, hOpt]
    dsimp [x_star]
    nlinarith
  have hV_sq : (V_safe V0 beta C_ref C_Q) ^ 2 ≤ (2 * beta * (x_star + s⁻¹)) ^ 2 := by
    nlinarith
  have hC_tot_pos : 0 < C_tot C_Q C_H := by
    unfold C_tot
    positivity
  have hE_step1 : E_sq C_H V0 beta C_ref C_Q ≤
      (1 / 2) * C_tot C_Q C_H * (2 * beta * (x_star + s⁻¹)) ^ 2 := by
    unfold E_sq
    nlinarith
  have hCQ_eq : C_Q = s ^ 2 * x_star * C_H := by
    dsimp [x_star]
    rw [hs2]
    dsimp [r]
    field_simp
  have hDen_pos : 0 < 1 + s ^ 2 * x_star := by positivity
  have hMid_eq :
      (1 / 2) * C_tot C_Q C_H * (2 * beta * (x_star + s⁻¹)) ^ 2 =
        2 * C_H * beta ^ 2 * x_star * ((s * x_star + 1) ^ 2 / (1 + s ^ 2 * x_star)) := by
    unfold C_tot
    rw [hCQ_eq]
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hDen_ne : 1 + s ^ 2 * x_star ≠ 0 := ne_of_gt hDen_pos
    have hSum_ne : s ^ 2 * x_star * C_H + C_H ≠ 0 := by positivity
    field_simp
    ring
  have hFrac : (s * x_star + 1) ^ 2 / (1 + s ^ 2 * x_star) ≤ 1 + x_star := by
    rw [div_le_iff₀ hDen_pos]
    nlinarith [sq_nonneg (s - 1)]
  have hE_star :
      E_sq C_H V0 beta C_ref C_Q_star = 2 * C_H * beta ^ 2 * x_star * (1 + x_star) :=
    shockley_queisser_closed_form hH hQs hOpt
  have hCoeff_pos : 0 < 2 * C_H * beta ^ 2 * x_star := by positivity
  rw [hE_star]
  rw [hMid_eq] at hE_step1
  nlinarith

/-- Theorem 6 (Strict Uniqueness): Any electrode with `C_Q ≠ C_Q_star` achieves strictly less
energy density than the Shockley–Queisser peak. -/
theorem shockley_queisser_strict_unique
    {C_H V0 beta C_ref C_Q C_Q_star : ℝ}
    (hH : 0 < C_H) (hRef : 0 < C_ref) (hBeta : 0 < beta)
    (hQ : 0 < C_Q) (hQs : 0 < C_Q_star)
    (hOpt : V_safe V0 beta C_ref C_Q_star = 2 * beta * (1 + C_Q_star / C_H))
    (hV_nonneg : 0 ≤ V_safe V0 beta C_ref C_Q)
    (hNe : C_Q ≠ C_Q_star) :
    E_sq C_H V0 beta C_ref C_Q < E_sq C_H V0 beta C_ref C_Q_star := by
  let x_star : ℝ := C_Q_star / C_H
  let r : ℝ := C_Q / C_Q_star
  let s : ℝ := Real.sqrt r
  have hx_star : 0 < x_star := div_pos hQs hH
  have hr : 0 < r := div_pos hQ hQs
  have hs : 0 < s := Real.sqrt_pos.mpr hr
  have hs2 : s ^ 2 = r := Real.sq_sqrt (le_of_lt hr)
  have hs_ne1 : s ≠ 1 := by
    intro h1
    have hr1 : r = 1 := by
      rw [← hs2, h1]
      norm_num
    have hEq : C_Q = C_Q_star := (div_eq_one_iff_eq (ne_of_gt hQs)).mp hr1
    exact hNe hEq
  have hH_ne : C_H ≠ 0 := ne_of_gt hH
  have hQs_ne : C_Q_star ≠ 0 := ne_of_gt hQs
  have hRef_ne : C_ref ≠ 0 := ne_of_gt hRef
  have hmul : C_Q / C_ref = r * (C_Q_star / C_ref) := by
    dsimp [r]
    field_simp
  have hlog_mul : Real.log (C_Q / C_ref) = Real.log r + Real.log (C_Q_star / C_ref) := by
    rw [hmul, Real.log_mul (ne_of_gt hr) (ne_of_gt (div_pos hQs hRef))]
  have hlog_r : Real.log r = 2 * Real.log s := by
    rw [← hs2, Real.log_pow]
    push_cast
    rfl
  have hlog_bound : -Real.log s ≤ s⁻¹ - 1 := by
    rw [← Real.log_inv]
    exact Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  have hV_diff : V_safe V0 beta C_ref C_Q =
      V_safe V0 beta C_ref C_Q_star - beta * (2 * Real.log s) := by
    unfold V_safe
    rw [hlog_mul, hlog_r]
    ring
  have hV_upper : V_safe V0 beta C_ref C_Q ≤ 2 * beta * (x_star + s⁻¹) := by
    rw [hV_diff, hOpt]
    dsimp [x_star]
    nlinarith
  have hV_sq : (V_safe V0 beta C_ref C_Q) ^ 2 ≤ (2 * beta * (x_star + s⁻¹)) ^ 2 := by
    nlinarith
  have hC_tot_pos : 0 < C_tot C_Q C_H := by
    unfold C_tot
    positivity
  have hE_step1 : E_sq C_H V0 beta C_ref C_Q ≤
      (1 / 2) * C_tot C_Q C_H * (2 * beta * (x_star + s⁻¹)) ^ 2 := by
    unfold E_sq
    nlinarith
  have hCQ_eq : C_Q = s ^ 2 * x_star * C_H := by
    dsimp [x_star]
    rw [hs2]
    dsimp [r]
    field_simp
  have hDen_pos : 0 < 1 + s ^ 2 * x_star := by positivity
  have hMid_eq :
      (1 / 2) * C_tot C_Q C_H * (2 * beta * (x_star + s⁻¹)) ^ 2 =
        2 * C_H * beta ^ 2 * x_star * ((s * x_star + 1) ^ 2 / (1 + s ^ 2 * x_star)) := by
    unfold C_tot
    rw [hCQ_eq]
    have hs_ne : s ≠ 0 := ne_of_gt hs
    have hDen_ne : 1 + s ^ 2 * x_star ≠ 0 := ne_of_gt hDen_pos
    have hSum_ne : s ^ 2 * x_star * C_H + C_H ≠ 0 := by positivity
    field_simp
    ring
  have hsq_pos : 0 < (s - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hs_ne1)
  have hFrac_lt : (s * x_star + 1) ^ 2 / (1 + s ^ 2 * x_star) < 1 + x_star := by
    rw [div_lt_iff₀ hDen_pos]
    nlinarith
  have hE_star :
      E_sq C_H V0 beta C_ref C_Q_star = 2 * C_H * beta ^ 2 * x_star * (1 + x_star) :=
    shockley_queisser_closed_form hH hQs hOpt
  have hCoeff_pos : 0 < 2 * C_H * beta ^ 2 * x_star := by positivity
  rw [hE_star]
  rw [hMid_eq] at hE_step1
  nlinarith

end SCBound
