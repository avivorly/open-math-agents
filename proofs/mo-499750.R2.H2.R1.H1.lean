import OMAReductions.R_mo_499750_R2_H2_R1

/-!
The logarithmic tangent inequality proves monotonicity of
x / (log x - 11/10) for x >= 32. This is the registered analytic
subgoal; the numerical prime-counting estimate is a separate hypothesis.
-/

theorem OMA.solution : OMA.R_mo_499750_R2_H2_R1.H1 := by
  intro a b ha hab
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hlog32 : (5 / 2 : ℝ) ≤ Real.log 32 := by
    have h := Real.log_pow (2 : ℝ) 5
    norm_num at h
    linarith
  have hloga : (5 / 2 : ℝ) ≤ Real.log a :=
    hlog32.trans (Real.log_le_log (by norm_num) ha)
  have hlogab : Real.log a ≤ Real.log b := Real.log_le_log ha0 hab
  have haDen : 0 < Real.log a - 11 / 10 := by linarith
  have hbDen : 0 < Real.log b - 11 / 10 := by linarith
  have htan := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at htan
  have hlin : a * (Real.log b - Real.log a) ≤ b - a := calc
    a * (Real.log b - Real.log a) ≤ a * (b / a - 1) :=
      mul_le_mul_of_nonneg_left htan ha0.le
    _ = b - a := by field_simp
  apply (div_le_div_iff₀ haDen hbDen).mpr
  have hnonneg : 0 ≤ (b - a) * (Real.log a - 21 / 10) :=
    mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  nlinarith

