import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R2.H3: hypothesis H3 of reduction Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R2
-- Upstream file: reductions/Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R2.lean

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2.H3 := by
  unfold OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R2.H3
  intro n p L hp hn hd j hj
  rw [Finset.mem_Icc] at hj
  obtain ⟨c, hc⟩ := dvd_trans (pow_dvd_pow p hj.2) hd
  have h2 : 2 ≤ p ^ j :=
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj.1
  generalize p ^ j = d at hc h2 ⊢
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, Nat.mul_zero] at hc
    omega
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  rw [Nat.mul_add, Nat.mul_one] at hc
  have hn' : n = (d - 1) + d * k := by omega
  have hm : n % d = d - 1 := by
    rw [hn', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega
