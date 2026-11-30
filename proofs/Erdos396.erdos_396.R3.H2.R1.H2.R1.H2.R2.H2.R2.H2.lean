import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2
-- Upstream file: reductions/Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R2.H2.R2.lean

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2 := by
  unfold OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H2
  intro n p j _ _ h
  have h1 : n % p ^ j ≤ n := Nat.mod_le n (p ^ j)
  omega
