import SquarefreeTranslate.Sieve
import SquarefreeTranslate.Divisibility

open scoped BigOperators

namespace SquarefreeTranslate

theorem admissible_exists (n : ℕ) : ∃ t, Admissible n t := by
  classical
  let Y := 2 * (n + 1)
  let q := Y.factorial^2
  let U := 8 * (n + 1) * (q + n + 1)
  let B := 4 * (n + 1) * U
  let offsets := ((Finset.Icc 1 n).filter Squarefree).image (· + q)
  let primes := (Finset.Ico (Y + 1) U).filter Nat.Prime
  have hq : 0 < q := pow_pos (Nat.factorial_pos _) _
  have hU : 0 < U := by dsimp [U]; positivity
  have hpr {p : ℕ} (hp : p ∈ primes) := Finset.mem_filter.mp hp
  have hfactor {p : ℕ} (hp : p.Prime) (hpY : p ≤ Y) : p * p ∣ q := by
    simpa [q, pow_two] using mul_dvd_mul (hp.dvd_factorial.mpr hpY) (hp.dvd_factorial.mpr hpY)
  have hsubset {r : ℕ} (hr : r ∈ offsets) :
      ∃ a, 1 ≤ a ∧ a ≤ n ∧ Squarefree a ∧ r = a + q := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨a, (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2, (Finset.mem_filter.mp ha).2, rfl⟩
  have hbound {a k : ℕ} (ha : a ≤ n) (hk : k < B) : a + q * (k + 1) < U * U := by
    have hscale : 8 * (n + 1) * q ≤ U := by
      exact Nat.mul_le_mul_left _ (by omega)
    have hlarge : 2 * (q * B) ≤ U * U := by
      calc
        _ = (8 * (n + 1) * q) * U := by dsimp [B]; ring
        _ ≤ _ := Nat.mul_le_mul_right U hscale
    have hsmall : 2 * n < U := by
      have hl : 8 * (q + n + 1) ≤ U := by
        calc
          _ ≤ (8 * (n + 1)) * (q + n + 1) := Nat.mul_le_mul_right _ (by omega)
          _ = U := rfl
      omega
    have hprod : q * (k + 1) ≤ q * B := Nat.mul_le_mul_left q (by omega)
    have hmono : U ≤ U * U := by
      simpa using (Nat.mul_le_mul_right U (show 1 ≤ U by omega))
    omega
  have hcop : ∀ p ∈ primes, (p * p).Coprime q := by
    intro p hp
    obtain ⟨hmem, hprime⟩ := hpr hp
    have hnot : ¬p ∣ Y.factorial := by
      rw [hprime.dvd_factorial]
      exact not_le_of_gt (Finset.mem_Ico.mp hmem).1
    simpa [q, pow_two] using (hprime.coprime_iff_not_dvd.mpr hnot).pow 2 2
  have hcover : ∀ r ∈ offsets, ∀ k < B, ∀ p : ℕ, p.Prime →
      p * p ∣ r + q * k → p ∈ primes := by
    intro r hr k hk p hp hd
    obtain ⟨a, ha, han, hs, rfl⟩ := hsubset hr
    have hd' : p * p ∣ a + q * (k + 1) := by
      simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd
    have hpY : Y + 1 ≤ p := by
      by_contra! h
      have hpd : p * p ∣ q * (k + 1) := (hfactor hp (by omega)).trans (dvd_mul_right _ _)
      exact Nat.squarefree_iff_prime_squarefree.mp hs p hp
        ((Nat.dvd_add_iff_left (m := a) hpd).mpr hd')
    have hpU : p < U := Nat.mul_self_lt_mul_self_iff.mp
      ((Nat.le_of_dvd (show 0 < a + q * (k + 1) by omega) hd').trans_lt (hbound han hk))
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hpY, hpU⟩, hp⟩
  have hsum : ∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2 ≤ 1 / (2 * ((n : ℚ) + 1)) := by
    have htail := sum_inv_square_interval (Y + 1) U (by dsimp [Y]; omega)
    have h := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by
      intro p _ _
      positivity : ∀ p ∈ Finset.Ico (Y + 1) U, p ∉ primes → (0 : ℚ) ≤ 1 / (p : ℚ)^2)).trans htail
    simpa [primes, Y] using h
  have hpcard : (primes.card : ℚ) ≤ U := by
    have h := Finset.card_le_card (Finset.filter_subset Nat.Prime (Finset.Ico (Y+1) U))
    have hU' : (Finset.Ico (Y+1) U).card ≤ U := by
      rw [Nat.card_Ico]
      exact Nat.sub_le ..
    exact_mod_cast h.trans hU'
  have hocard : (offsets.card : ℚ) ≤ n := by
    have h := Finset.card_image_le (s := (Finset.Icc 1 n).filter Squarefree) (f := (· + q))
    have hsub := Finset.card_le_card (Finset.filter_subset Squarefree (Finset.Icc 1 n))
    have hsize : (Finset.Icc 1 n).card = n := by simp [Nat.card_Icc]
    exact_mod_cast (h.trans hsub).trans_eq hsize
  have hcount : (offsets.card : ℚ) *
      ((B : ℚ) * (∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2) + primes.card) < B := by
    have hB : (B : ℚ) = 4 * ((n : ℚ) + 1) * (U : ℚ) := by dsimp [B]; push_cast; ring
    have hscaled := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℚ) B)
    have hhalf : (B : ℚ) * (1 / (2 * ((n : ℚ) + 1))) = 2 * (U : ℚ) := by
      rw [hB]
      field_simp
      norm_num
    rw [hhalf] at hscaled
    have hUp : (0 : ℚ) < U := by exact_mod_cast hU
    calc
      _ ≤ (n : ℚ) * (2 * (U : ℚ) + U) := by
        exact mul_le_mul hocard (add_le_add hscaled hpcard) (by positivity) (by positivity)
      _ < _ := by rw [hB]; nlinarith
  obtain ⟨k, _, hk⟩ := exists_squarefree_offsets offsets primes q B hcop hcover hcount
  refine ⟨q * (k + 1), Nat.mul_pos hq (Nat.succ_pos k), fun a ha han => ?_⟩
  constructor
  · intro hs
    have hmem : a + q ∈ offsets := Finset.mem_image.mpr
      ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ha, han⟩, hs⟩, rfl⟩
    simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk _ hmem
  · intro hs
    refine Nat.squarefree_iff_prime_squarefree.mpr (fun p hp hdp => ?_)
    have hpY : p ≤ Y := by
      have hp_a : p ≤ a := Nat.le_of_dvd ha ((dvd_mul_right _ _).trans hdp)
      dsimp [Y]
      omega
    apply Nat.squarefree_iff_prime_squarefree.mp hs p hp
    exact Nat.dvd_add hdp ((hfactor hp hpY).trans (dvd_mul_right _ _))

end SquarefreeTranslate
