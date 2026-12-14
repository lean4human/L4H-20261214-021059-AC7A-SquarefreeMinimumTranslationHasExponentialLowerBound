import SquarefreeTranslate.Sieve

open scoped BigOperators

namespace SquarefreeTranslate

theorem squarefree_in_reduced_progression {q r : ℕ} (hr : 0 < r) (hrq : r ≤ q)
    (hcop : r.Coprime q) :
    ∃ m, 0 < m ∧ m ≤ 25 * q^2 ∧ Squarefree m ∧ m ≡ r [MOD q] := by
  classical
  have hq : 0 < q := hr.trans_le hrq
  let B := 25 * q
  let U := 5 * q + 1
  let primes := (Finset.Ico 2 U).filter (fun p => p.Prime ∧ ¬p ∣ q)
  have hmem {p : ℕ} (hp : p ∈ primes) : p.Prime ∧ ¬p ∣ q :=
    (Finset.mem_filter.mp hp).2
  have hbound {k : ℕ} (hk : k < B) : r + q * k ≤ 25 * q^2 := by
    calc
      r + q * k ≤ q * (k + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ q * B := Nat.mul_le_mul_left q (by omega)
      _ = 25 * q^2 := by dsimp [B]; ring
  have hsum : ∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2 ≤ 3 / 4 := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) ?_)
      (sum_inv_square_from_two (U := U) (by omega))
    exact fun _ _ _ => by positivity
  have hcard : (primes.card : ℚ) ≤ 5 * q := by
    have hc := Finset.card_le_card (Finset.filter_subset (fun p => p.Prime ∧ ¬p ∣ q)
      (Finset.Ico 2 U))
    have hc' : (Finset.Ico 2 U).card ≤ 5 * q := by
      rw [Nat.card_Ico]
      omega
    exact_mod_cast hc.trans hc'
  have hcount : (({r} : Finset ℕ).card : ℚ) *
      ((B : ℚ) * (∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2) + primes.card) < B := by
    simp only [Finset.card_singleton, Nat.cast_one, one_mul]
    have hscaled := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℚ) B)
    have hpos : (0 : ℚ) < q := by exact_mod_cast hq
    dsimp [B] at hscaled ⊢
    push_cast at hscaled ⊢
    linarith
  have hcover : ∀ a ∈ ({r} : Finset ℕ), ∀ k < B, ∀ p : ℕ, p.Prime →
      p * p ∣ a + q * k → p ∈ primes := by
    intro a ha k hk p hp hd
    rw [Finset.mem_singleton] at ha
    subst a
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, ?_⟩, hp, ?_⟩
    · have hb : p * p ≤ (5 * q) * (5 * q) := by
        convert (Nat.le_of_dvd (show 0 < r + q * k by omega) hd).trans (hbound hk) using 1
        ring
      have hpq : p ≤ 5 * q := Nat.mul_self_le_mul_self_iff.mp hb
      omega
    · intro hpq
      have hpa : p ∣ r + q * k := (dvd_mul_right _ _).trans hd
      have hpr : p ∣ r := (Nat.dvd_add_iff_left (m := r) (hpq.trans (dvd_mul_right q k))).mpr hpa
      exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_right hpq).symm) hpr

  obtain ⟨k, hk, hs⟩ := exists_squarefree_offsets {r} primes q B
    (fun p hp => by
      simpa [pow_two] using ((hmem hp).1.coprime_pow_of_not_dvd
        (m := 2) (hmem hp).2).symm) hcover hcount
  exact ⟨r + q * k, by omega, hbound hk, hs r (Finset.mem_singleton_self _),
    Nat.add_modEq_left_iff.mpr (dvd_mul_right q k)⟩

end SquarefreeTranslate
