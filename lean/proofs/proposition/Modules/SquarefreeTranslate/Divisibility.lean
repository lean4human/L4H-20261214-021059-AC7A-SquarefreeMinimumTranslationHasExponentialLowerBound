import SquarefreeTranslate.Progression

open scoped BigOperators

namespace SquarefreeTranslate

def Admissible (n t : ℕ) : Prop :=
  0 < t ∧ ∀ a : ℕ, 1 ≤ a → a ≤ n → (Squarefree a ↔ Squarefree (a + t))

private theorem reduced_complement {p q t : ℕ} (hq : 0 < q) (hpq : p ∣ q)
    (hpt : ¬p ∣ t) :
    ∃ r : ℕ, 0 < r ∧ r ≤ q ∧ ¬p ∣ r ∧ q ∣ r + t := by
  let r := q - t % q
  have hrem := Nat.mod_lt t hq
  have hr : 0 < r := by dsimp [r]; omega
  have hrq : r ≤ q := Nat.sub_le ..
  have hsum : r + t % q = q := by dsimp [r]; omega
  have hdiv : q ∣ r + t := by
    apply Nat.modEq_zero_iff_dvd.mp
    have h := (Nat.mod_modEq t q).symm.add_left r
    rw [hsum] at h
    exact h.trans Nat.modulus_modEq_zero
  refine ⟨r, hr, hrq, ?_, hdiv⟩
  intro hpr
  exact hpt ((Nat.dvd_add_iff_right (n := t) hpr).mpr (hpq.trans hdiv))

private theorem squarefree_complement_prime {p t : ℕ} (hp : p.Prime) (ht : ¬p ∣ t) :
    ∃ m, 0 < m ∧ m ≤ 25 * p^2 ∧ Squarefree m ∧ ¬p ∣ m ∧ p ∣ m + t := by
  obtain ⟨r, hr, hrq, hpr, hres⟩ := reduced_complement hp.pos dvd_rfl ht
  obtain ⟨m, hm, hbound, hs, he⟩ := squarefree_in_reduced_progression hr hrq
    (hp.coprime_iff_not_dvd.mpr hpr).symm
  exact ⟨m, hm, hbound, hs, fun hd => hpr ((he.dvd_iff dvd_rfl).mp hd),
    ((he.add_right t).dvd_iff dvd_rfl).mpr hres⟩

theorem prime_square_dvd_of_admissible {n t p : ℕ} (ht : Admissible n t)
    (hp : p.Prime) (hpn : 25 * p^4 ≤ n) : p^2 ∣ t := by
  by_contra h
  suffices hex :
      ∃ a : ℕ, 0 < a ∧ a ≤ 25 * p^4 ∧ Squarefree a ∧ p^2 ∣ a + t by
    obtain ⟨a, ha, han, hs, hdiv⟩ := hex
    exact (Nat.squarefree_iff_prime_squarefree.mp
      ((ht.2 a ha (han.trans hpn)).mp hs) p hp) (by simpa [pow_two] using hdiv)
  by_cases hpt : p ∣ t
  · obtain ⟨u, rfl⟩ := hpt
    have hu : ¬p ∣ u := fun hd => h (by simpa [pow_two] using mul_dvd_mul_left p hd)
    obtain ⟨b, hb, hbound, hs, hpb, hdiv⟩ := squarefree_complement_prime hp hu
    refine ⟨p * b, Nat.mul_pos hp.pos hb, ?_,
      (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr hpb)).mpr ⟨hp.squarefree, hs⟩, ?_⟩
    · calc
        p * b ≤ p * (25 * p^2) := Nat.mul_le_mul_left p hbound
        _ ≤ 25 * p^4 := by
          have hle : p^3 ≤ p^4 := Nat.pow_le_pow_right hp.pos (by decide)
          calc
            p * (25 * p^2) = 25 * p^3 := by ring
            _ ≤ _ := Nat.mul_le_mul_left _ hle
    · rw [← Nat.mul_add]
      simpa [pow_two] using mul_dvd_mul_left p hdiv
  · obtain ⟨r, hr, hrq, hpr, hres⟩ :=
      reduced_complement (pow_pos hp.pos 2) (dvd_pow dvd_rfl (by decide : 2 ≠ 0)) hpt
    have hcop := (hp.coprime_iff_not_dvd.mpr hpr).symm.pow_right 2
    obtain ⟨a, ha, hab, hs, he⟩ := squarefree_in_reduced_progression hr hrq hcop
    exact ⟨a, ha, by simpa [← pow_mul] using hab, hs,
      ((he.add_right t).dvd_iff dvd_rfl).mpr hres⟩

theorem primorial_square_dvd_of_admissible {n t x : ℕ} (ht : Admissible n t)
    (hx : 25 * x^4 ≤ n) : (primorial x)^2 ∣ t := by
  classical
  rw [primorial, ← Finset.prod_pow]
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hne => ?_) (fun p hp => ?_)
  · have hpp := (Finset.mem_filter.mp hp).2
    have hqp := (Finset.mem_filter.mp hq).2
    exact Nat.coprime_iff_isRelPrime.mp (Nat.coprime_pow_primes _ _ hpp hqp hne)
  · have hp' := Finset.mem_filter.mp hp
    apply prime_square_dvd_of_admissible ht hp'.2
    have hp_le : p ≤ x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp'.1)
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp_le _)).trans hx

end SquarefreeTranslate
