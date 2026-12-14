import Mathlib

open scoped BigOperators

namespace SquarefreeTranslate

private theorem count_bad_residue {r q d B : ℕ} (hcop : d.Coprime q) :
    ((Finset.range B).filter (fun k => d ∣ r + q * k)).card ≤ B / d + 1 := by
  rw [← Finset.card_range (B / d + 1)]
  refine Finset.card_le_card_of_injOn (fun k => k / d) ?_ ?_
  · intro k hk
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right hk.1.le)
  · intro k hk l hl hkl
    simp only [Finset.mem_coe, Finset.mem_filter] at hk hl
    have hmod : r + q * k ≡ r + q * l [MOD d] :=
      (Nat.modEq_zero_iff_dvd.mpr hk.2).trans (Nat.modEq_zero_iff_dvd.mpr hl.2).symm
    have hsame : k ≡ l [MOD d] :=
      Nat.ModEq.cancel_left_of_coprime hcop (Nat.ModEq.add_left_cancel' r hmod)
    have hkr := Nat.mod_add_div k d
    have hlr := Nat.mod_add_div l d
    change k / d = l / d at hkl
    change k % d = l % d at hsame
    rw [hkl, hsame] at hkr
    exact hkr.symm.trans hlr

private theorem inv_square_le_telescope (d : ℕ) (hd : 2 ≤ d) :
    (1 : ℚ) / (d : ℚ)^2 ≤ 1 / ((d : ℚ) - 1) - 1 / (d : ℚ) := by
  have h₁ : (0 : ℚ) < d := by exact_mod_cast (show 0 < d by omega)
  have h₂ : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (1 : ℚ) < d := by exact_mod_cast (show 1 < d by omega)
    linarith
  field_simp
  nlinarith

theorem sum_inv_square_interval (L U : ℕ) (hL : 2 ≤ L) :
    ∑ d ∈ Finset.Ico L U, (1 : ℚ) / (d : ℚ)^2 ≤ 1 / ((L : ℚ) - 1) := by
  have hnonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ (1 : ℚ) / ((k : ℚ) - 1) := by
    apply one_div_nonneg.mpr
    exact sub_nonneg.mpr (by exact_mod_cast hk)
  by_cases hLU : L ≤ U
  · suffices h : ∑ d ∈ Finset.Ico L U, (1 : ℚ) / (d : ℚ)^2 ≤
        1 / ((L : ℚ) - 1) - 1 / ((U : ℚ) - 1) by linarith [hnonneg U (by omega)]
    induction U, hLU using Nat.le_induction with
    | base => simp
    | succ U hLU ih =>
      rw [Nat.Ico_succ_right_eq_insert_Ico hLU,
        Finset.sum_insert (by simp)]
      have hstep := inv_square_le_telescope U (hL.trans hLU)
      push_cast
      rw [add_sub_cancel_right]
      linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact hnonneg L (by omega)

theorem sum_inv_square_from_two {U : ℕ} (hU : 3 ≤ U) :
    ∑ d ∈ Finset.Ico 2 U, (1 : ℚ) / (d : ℚ)^2 ≤ 3 / 4 := by
  rw [← Finset.insert_Ico_succ_left_eq_Ico (show 2 < U by omega),
    Finset.sum_insert (by simp)]
  norm_num
  have h := sum_inv_square_interval 3 U (by decide)
  norm_num at h
  linarith

/-- A finite sieve for several offsets in the same arithmetic progression. -/
theorem exists_squarefree_offsets (offsets primes : Finset ℕ) (q B : ℕ)
    (hcop : ∀ p ∈ primes, (p * p).Coprime q)
    (hcover : ∀ r ∈ offsets, ∀ k < B, ∀ p : ℕ, p.Prime →
      p * p ∣ r + q * k → p ∈ primes)
    (hcount : (offsets.card : ℚ) *
      ((B : ℚ) * (∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2) + primes.card) < B) :
    ∃ k < B, ∀ r ∈ offsets, Squarefree (r + q * k) := by
  classical
  let badFor (r p : ℕ) := (Finset.range B).filter (fun k => p * p ∣ r + q * k)
  let badAt (r : ℕ) := primes.biUnion (badFor r)
  let bad := offsets.biUnion badAt
  have perPrime {r p : ℕ} (hp : p ∈ primes) :
      ((badFor r p).card : ℚ) ≤ (B : ℚ) * (1 / (p : ℚ)^2) + 1 := by
    have hnat := count_bad_residue (r := r) (B := B) (hcop p hp)
    have hcast : ((badFor r p).card : ℚ) ≤ ((B / (p * p) : ℕ) : ℚ) + 1 := by
      exact_mod_cast hnat
    have hdiv : ((B / (p * p) : ℕ) : ℚ) ≤ (B : ℚ) / ((p * p : ℕ) : ℚ) :=
      Nat.cast_div_le
    calc
      _ ≤ (B : ℚ) / ((p * p : ℕ) : ℚ) + 1 := hcast.trans (add_le_add hdiv le_rfl)
      _ = _ := by simp [div_eq_mul_inv, pow_two]
  have perOffset (r : ℕ) : ((badAt r).card : ℚ) ≤
      (B : ℚ) * (∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2) + primes.card := by
    have hnat : (badAt r).card ≤ ∑ p ∈ primes, (badFor r p).card := Finset.card_biUnion_le
    have hcast : ((badAt r).card : ℚ) ≤ ∑ p ∈ primes, ((badFor r p).card : ℚ) := by
      exact_mod_cast hnat
    refine hcast.trans ?_
    have hcard : (primes.card : ℚ) = ∑ _ ∈ primes, (1 : ℚ) := by simp
    rw [Finset.mul_sum, hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun p hp => perPrime hp)
  have allBad : (bad.card : ℚ) ≤ (offsets.card : ℚ) *
      ((B : ℚ) * (∑ p ∈ primes, (1 : ℚ) / (p : ℚ)^2) + primes.card) := by
    have hnat : bad.card ≤ ∑ r ∈ offsets, (badAt r).card := Finset.card_biUnion_le
    have hcast : (bad.card : ℚ) ≤ ∑ r ∈ offsets, ((badAt r).card : ℚ) := by
      exact_mod_cast hnat
    refine hcast.trans ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r _ => perOffset r
  have hdiff : (Finset.range B \ bad).Nonempty := by
    apply Finset.sdiff_nonempty_of_card_lt_card
    rw [Finset.card_range]
    exact_mod_cast allBad.trans_lt hcount
  obtain ⟨k, hk⟩ := hdiff
  have hkB := Finset.mem_range.mp (Finset.mem_sdiff.mp hk).1
  refine ⟨k, hkB, fun r hr => Nat.squarefree_iff_prime_squarefree.mpr ?_⟩
  intro p hp hd
  apply (Finset.mem_sdiff.mp hk).2
  refine Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_biUnion.mpr ⟨p, hcover r hr k hkB p hp hd, ?_⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkB, hd⟩

end SquarefreeTranslate
