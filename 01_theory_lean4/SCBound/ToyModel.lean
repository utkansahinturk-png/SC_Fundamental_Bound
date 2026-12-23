/-
Copyright (c) 2026 Utkan Sahinturk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Utkan Sahinturk
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Toy Model (v0.1): Fundamental Supercapacitor Energy Bounds

Baseline algebraic bounds combining quantum capacitance `C_Q`, electrical double-layer
capacitance `C_EDL`, and electrochemical stability window `U_ox - U_red`.
-/

namespace SCBound

/-- Total differential capacitance from series combination of `C_Q` and `C_EDL`. -/
noncomputable def C_tot (C_Q C_EDL : ℝ) : ℝ :=
  (C_Q * C_EDL) / (C_Q + C_EDL)

/-- Theorem 1a: For positive `C_Q` and `C_EDL`, total capacitance is strictly below `C_EDL`. -/
theorem C_tot_lt_EDL {C_Q C_EDL : ℝ} (hQ : 0 < C_Q) (hE : 0 < C_EDL) :
    C_tot C_Q C_EDL < C_EDL := by
  unfold C_tot
  have hsum : 0 < C_Q + C_EDL := by linarith
  rw [div_lt_iff₀ hsum]
  nlinarith

/-- Theorem 1b: Total capacitance is strictly bounded above by `C_Q`. -/
theorem C_tot_lt_Q {C_Q C_EDL : ℝ} (hQ : 0 < C_Q) (hE : 0 < C_EDL) :
    C_tot C_Q C_EDL < C_Q := by
  unfold C_tot
  have hsum : 0 < C_Q + C_EDL := by linarith
  rw [div_lt_iff₀ hsum]
  nlinarith

/-- Theorem 2a: Exact identity separating the Helmholtz ceiling and quantum voltage loss. -/
theorem quantum_energy_deficit_identity
    {C_H V phi_Q sigma_f : ℝ} (hC : 0 < C_H) (hV : V = phi_Q + sigma_f / C_H) :
    sigma_f * phi_Q + sigma_f ^ 2 / (2 * C_H)
      = (1 / 2) * C_H * V ^ 2 - (1 / 2) * C_H * phi_Q ^ 2 := by
  rw [hV]
  have hne : C_H ≠ 0 := ne_of_gt hC
  field_simp
  ring

/-- Theorem 2b: Any electrode with monotone non-negative quantum shift is bounded by
`1/2 * C_H * V^2`. -/
theorem helmholtz_energy_upper_bound
    {C_H V phi_Q sigma_f E : ℝ}
    (hC : 0 < C_H) (hV : V = phi_Q + sigma_f / C_H)
    (hE : E ≤ sigma_f * phi_Q + sigma_f ^ 2 / (2 * C_H)) :
    E ≤ (1 / 2) * C_H * V ^ 2 := by
  have hid := quantum_energy_deficit_identity hC hV
  have hsq : 0 ≤ (1 / 2) * C_H * phi_Q ^ 2 := by positivity
  linarith

/-- Theorem 3a: Safe symmetric cell voltage window cannot exceed the electrolyte ESW. -/
theorem symmetric_cell_window_le_ESW {U_red U_ox U_pzc : ℝ} :
    2 * min (U_ox - U_pzc) (U_pzc - U_red) ≤ U_ox - U_red := by
  have h1 : min (U_ox - U_pzc) (U_pzc - U_red) ≤ U_ox - U_pzc := min_le_left _ _
  have h2 : min (U_ox - U_pzc) (U_pzc - U_red) ≤ U_pzc - U_red := min_le_right _ _
  linarith

/-- Theorem 3b: Symmetric cell energy ceiling combining `C_Q`, `C_H`, and PZC alignment. -/
theorem symmetric_cell_energy_bound
    {C_Q C_H U_red U_ox U_pzc V_cell : ℝ}
    (hQ : 0 < C_Q) (hH : 0 < C_H)
    (hV0 : 0 ≤ V_cell)
    (hV_hi : V_cell ≤ 2 * (U_ox - U_pzc))
    (hV_lo : V_cell ≤ 2 * (U_pzc - U_red)) :
    (1 / 8) * C_tot C_Q C_H * V_cell ^ 2 ≤ (1 / 8) * C_H * (U_ox - U_red) ^ 2 := by
  have hC : C_tot C_Q C_H ≤ C_H := le_of_lt (C_tot_lt_EDL hQ hH)
  have hV_esw : V_cell ≤ U_ox - U_red := by linarith
  have hVsq : V_cell ^ 2 ≤ (U_ox - U_red) ^ 2 := by nlinarith
  have h1 : C_tot C_Q C_H * V_cell ^ 2 ≤ C_H * V_cell ^ 2 := by
    nlinarith [sq_nonneg V_cell]
  have h2 : C_H * V_cell ^ 2 ≤ C_H * (U_ox - U_red) ^ 2 := by
    nlinarith
  linarith

end SCBound
