import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3
-- Upstream file: reductions/Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R3.lean

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R3.H2
  intro n p hp _ j h
  exact Nat.div_eq_of_lt (Nat.lt_pow_of_log_lt hp.one_lt h)
