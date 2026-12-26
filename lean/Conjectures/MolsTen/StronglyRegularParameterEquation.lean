import Mathlib

theorem Conjectures.MolsTen.StronglyRegularParameterEquation : ∀ (v k lam mu : ℕ) (adj : Fin v → Fin v → Bool), 0 < v → (∀ x y : Fin v, adj x y = adj y x) → (∀ x : Fin v, adj x x = false) → (∀ x : Fin v, (Finset.univ.filter (fun y => adj x y = true)).card = k) → (∀ x y : Fin v, x ≠ y → adj x y = true → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = lam) → (∀ x y : Fin v, x ≠ y → adj x y = false → (Finset.univ.filter (fun z => adj x z = true ∧ adj y z = true)).card = mu) → ((v : ℤ) - k - 1) * mu = k * ((k : ℤ) - lam - 1) := by
  intro v k lam mu adj hv hsymm hirr hdeg hlam hmu
  classical
  obtain ⟨x0⟩ : Nonempty (Fin v) := ⟨⟨0, hv⟩⟩
  set ind : Fin v → Fin v → ℤ :=
    fun x y => if adj x y = true then 1 else 0 with hind
  have hsum_ind : ∀ x : Fin v, ∑ y : Fin v, ind x y = k := by
    intro x
    rw [hind]
    simp only []
    rw [Finset.sum_boole, hdeg x]
  have hcommon : ∀ z : Fin v, z ≠ x0 →
      (∑ y : Fin v, ind x0 y * ind z y)
        = if adj x0 z = true then (lam : ℤ) else (mu : ℤ) := by
    intro z hz
    have hcong : ∀ y : Fin v, ind x0 y * ind z y
        = if adj x0 y = true ∧ adj z y = true then (1 : ℤ) else 0 := by
      intro y
      rw [hind]
      simp only []
      by_cases h1 : adj x0 y = true <;> by_cases h2 : adj z y = true <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl (fun y _ => hcong y), Finset.sum_boole]
    by_cases hadj : adj x0 z = true
    · rw [if_pos hadj, hlam x0 z (Ne.symm hz) hadj]
    · have hadj' : adj x0 z = false := by
        cases h : adj x0 z with
        | false => rfl
        | true => exact absurd h hadj
      rw [if_neg hadj, hmu x0 z (Ne.symm hz) hadj']
  -- First evaluation: paths of length two from x0
  have hpath : ∑ z ∈ Finset.univ.erase x0, ∑ y : Fin v, ind x0 y * ind z y
      = (k : ℤ) * (k - 1) := by
    rw [Finset.sum_comm]
    have hinner : ∀ y : Fin v,
        ∑ z ∈ Finset.univ.erase x0, ind x0 y * ind z y
          = ind x0 y * (k - ind x0 y) := by
      intro y
      rw [← Finset.mul_sum]
      congr 1
      have htotal : ∑ z : Fin v, ind z y = k := by
        have h := hsum_ind y
        rw [← h]
        apply Finset.sum_congr rfl
        intro z _
        rw [hind]
        simp only []
        rw [hsymm z y]
      have hsplit := Finset.add_sum_erase Finset.univ (fun z => ind z y)
        (Finset.mem_univ x0)
      rw [htotal] at hsplit
      linarith
    rw [Finset.sum_congr rfl (fun y _ => hinner y)]
    have hexp : ∀ y : Fin v, ind x0 y * ((k : ℤ) - ind x0 y)
        = k * ind x0 y - ind x0 y := by
      intro y
      rw [hind]
      simp only []
      by_cases h : adj x0 y = true <;> simp [h] <;> ring
    rw [Finset.sum_congr rfl (fun y _ => hexp y), Finset.sum_sub_distrib,
      ← Finset.mul_sum, hsum_ind x0]
    ring
  -- Second evaluation: split by adjacency to x0
  have hsplit_eval : ∑ z ∈ Finset.univ.erase x0, ∑ y : Fin v, ind x0 y * ind z y
      = (v - 1 : ℤ) * mu + (lam - mu) * k := by
    have hcong : ∀ z ∈ Finset.univ.erase x0,
        (∑ y : Fin v, ind x0 y * ind z y)
          = mu + if adj x0 z = true then ((lam : ℤ) - mu) else 0 := by
      intro z hz
      rw [Finset.mem_erase] at hz
      rw [hcommon z hz.1]
      by_cases h : adj x0 z = true <;> simp [h]
    rw [Finset.sum_congr rfl hcong, Finset.sum_add_distrib]
    have hcard_erase : (Finset.univ.erase x0).card = v - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ x0), Finset.card_univ,
        Fintype.card_fin]
    have hsum_const : ∑ _z ∈ Finset.univ.erase x0, (mu : ℤ)
        = (v - 1 : ℤ) * mu := by
      rw [Finset.sum_const, hcard_erase, nsmul_eq_mul,
        Nat.cast_sub hv, Nat.cast_one]
    have hsum_ite : ∑ z ∈ Finset.univ.erase x0,
          (if adj x0 z = true then ((lam : ℤ) - mu) else 0)
        = (lam - mu) * k := by
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.erase x0).filter (fun z => adj x0 z = true)
          = Finset.univ.filter (fun z => adj x0 z = true) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ,
          true_and, and_true]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h
          refine ⟨?_, h⟩
          intro hzx
          subst hzx
          rw [hirr z] at h
          exact Bool.false_ne_true h
      rw [hfilter, Finset.sum_const, hdeg x0, nsmul_eq_mul]
      ring
    rw [hsum_const, hsum_ite]
  rw [hsplit_eval] at hpath
  have hv1 : (1 : ℤ) ≤ v := by exact_mod_cast hv
  push_cast at hpath ⊢
  linarith [hpath]
