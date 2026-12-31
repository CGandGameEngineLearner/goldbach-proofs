import Conjectures.EdgePublic.FerroLabelledMixingWindow.OrbitAndEntropy

namespace FerroPermCmp

open Finset BigOperators

section PartitionCountAndTail

lemma card_antitone_weights_le (N p : ℕ) (hN : 1 ≤ N) :
    let z0 : Fin N := ⟨0, hN⟩
    (Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
      (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
      (∑ a : Fin N, (nu a).1 = N) ∧ (N - (nu z0).1 = p))).card ≤ 2 ^ p := by
  intro z0
  let S := Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
    (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
    (∑ a : Fin N, (nu a).1 = N) ∧ (N - (nu z0).1 = p))
  let fval (nu : Fin N → Fin (N + 1)) (i : ℕ) : ℕ :=
    if h : i + 1 < N then (nu ⟨i + 1, h⟩).1 else 0
  let toSet (nu : Fin N → Fin (N + 1)) : Finset (Fin p) :=
    Finset.univ.filter fun m : Fin p =>
      ∃ r : ℕ, r < p ∧ ∑ j ∈ Finset.range (r + 1), fval nu j = m.1 + 1
  have hsum_f : ∀ nu ∈ S, ∑ j ∈ Finset.range p, fval nu j = p := by
    intro nu hnu
    obtain ⟨hanti, hsum, hp⟩ := (Finset.mem_filter.mp hnu).2
    have hnu0_le : (nu z0).1 ≤ N := by
      calc (nu z0).1 ≤ ∑ a : Fin N, (nu a).1 :=
            Finset.single_le_sum (f := fun a : Fin N => (nu a).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
        _ = N := hsum
    have hsum_all : ∑ j ∈ Finset.range (N - 1), fval nu j = p := by
      have h1 : (nu z0).1 + ∑ a ∈ Finset.univ.erase z0, (nu a).1 = N := by
        rw [Finset.add_sum_erase Finset.univ (fun a : Fin N => (nu a).1) (Finset.mem_univ z0)]
        exact hsum
      have h2 : ∑ j ∈ Finset.range (N - 1), fval nu j = ∑ a ∈ Finset.univ.erase z0, (nu a).1 := by
        refine Finset.sum_bij (fun j hj => (⟨j + 1, by have := Finset.mem_range.mp hj; omega⟩ : Fin N))
          ?_ ?_ ?_ ?_
        · intro j hj; exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [z0]), Finset.mem_univ _⟩
        · intro j₁ _ j₂ _ h; have := congr_arg Fin.val h; dsimp only at this; omega
        · intro a ha
          have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp ha).1)
          exact ⟨a.1 - 1, Finset.mem_range.mpr (by have := a.2; omega), Fin.ext (by simp; omega)⟩
        · intro j hj
          have hlt : j + 1 < N := by have := Finset.mem_range.mp hj; omega
          simp [fval, hlt]
      omega
    have hanti_f : ∀ i j, i ≤ j → fval nu j ≤ fval nu i := by
      intro i j hij
      dsimp only [fval]
      split_ifs with hj hi
      · by_cases heq : i = j
        · subst heq; exact le_rfl
        · exact hanti ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hzero_ge_p : ∀ j, p ≤ j → fval nu j = 0 := by
      intro j hj
      by_contra hpos
      have hge1 : 1 ≤ fval nu j := Nat.pos_of_ne_zero hpos
      have hj_lt : j + 1 < N := by
        by_contra hge; apply hpos; simp [fval, hge]
      have hsum_gt : p + 1 ≤ ∑ i ∈ Finset.range (j + 1), fval nu i := by
        calc p + 1 ≤ j + 1 := by omega
          _ = ∑ _i ∈ Finset.range (j + 1), 1 := by simp
          _ ≤ ∑ i ∈ Finset.range (j + 1), fval nu i :=
              Finset.sum_le_sum fun i hi => hge1.trans (hanti_f i j (by have := Finset.mem_range.mp hi; omega))
      have hle_all : ∑ i ∈ Finset.range (j + 1), fval nu i ≤ ∑ i ∈ Finset.range (N - 1), fval nu i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      omega
    by_cases hp_le : p ≤ N - 1
    · calc ∑ j ∈ Finset.range p, fval nu j
          = ∑ j ∈ Finset.range (N - 1), fval nu j :=
            Finset.sum_subset (Finset.range_mono hp_le) fun j _ hnot =>
              hzero_ge_p j (not_lt.mp (by simpa using hnot))
        _ = p := hsum_all
    · calc ∑ j ∈ Finset.range p, fval nu j
          = ∑ j ∈ Finset.range (N - 1), fval nu j :=
            (Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hnot => by
              have : N - 1 ≤ j := not_lt.mp (by simpa using hnot)
              simp [fval, show ¬ (j + 1 < N) by omega]).symm
        _ = p := hsum_all
  have hinj : ∀ nu₁ ∈ S, ∀ nu₂ ∈ S, toSet nu₁ = toSet nu₂ → nu₁ = nu₂ := by
    intro nu₁ h1 nu₂ h2 heq
    have hsum1 := hsum_f nu₁ h1
    have hsum2 := hsum_f nu₂ h2
    have hanti1 : ∀ i j, i ≤ j → fval nu₁ j ≤ fval nu₁ i := by
      intro i j hij; dsimp only [fval]; split_ifs with hj hi
      · by_cases he : i = j; · subst he; exact le_rfl
        · exact (Finset.mem_filter.mp h1).2.1 ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hanti2 : ∀ i j, i ≤ j → fval nu₂ j ≤ fval nu₂ i := by
      intro i j hij; dsimp only [fval]; split_ifs with hj hi
      · by_cases he : i = j; · subst he; exact le_rfl
        · exact (Finset.mem_filter.mp h2).2.1 ⟨i + 1, hi⟩ ⟨j + 1, hj⟩ (Fin.mk_lt_mk.mpr (by omega))
      · omega
      · exact Nat.zero_le _
      · exact le_rfl
    have hf_eq : ∀ i : ℕ, fval nu₁ i = fval nu₂ i := by
      intro i
      induction i using Nat.strong_induction_on with
      | ind i ih =>
        by_cases hip : i < p
        · have hpre : ∑ j ∈ Finset.range i, fval nu₁ j = ∑ j ∈ Finset.range i, fval nu₂ j :=
            Finset.sum_congr rfl fun j hj => ih j (Finset.mem_range.mp hj)
          set T := ∑ j ∈ Finset.range i, fval nu₁ j
          have hT_le : T ≤ p := by
            rw [← hsum1]
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (le_of_lt hip))
          by_cases hTp : T = p
          · have h01 : fval nu₁ i = 0 := by
              have hle : ∑ j ∈ Finset.range (i + 1), fval nu₁ j ≤ p := by
                rw [← hsum1]; exact Finset.sum_le_sum_of_subset (Finset.range_mono hip)
              rw [Finset.sum_range_succ] at hle; omega
            have h02 : fval nu₂ i = 0 := by
              have hle : ∑ j ∈ Finset.range (i + 1), fval nu₂ j ≤ p := by
                rw [← hsum2]; exact Finset.sum_le_sum_of_subset (Finset.range_mono hip)
              rw [Finset.sum_range_succ] at hle; omega
            rw [h01, h02]
          · have hT_lt : T < p := lt_of_le_of_ne hT_le hTp
            have hpos1 : 1 ≤ fval nu₁ i := by
              by_contra h0
              have hz : fval nu₁ i = 0 := by omega
              have hall : ∀ j, i ≤ j → fval nu₁ j = 0 := fun j hij =>
                Nat.eq_zero_of_le_zero ((hanti1 i j hij).trans hz.le)
              have heq_p : ∑ j ∈ Finset.range p, fval nu₁ j = T :=
                (Finset.sum_subset (Finset.range_mono (le_of_lt hip)) fun j _ hnot =>
                  hall j (not_lt.mp (by simpa using hnot))).symm
              omega
            have hpos2 : 1 ≤ fval nu₂ i := by
              by_contra h0
              have hz : fval nu₂ i = 0 := by omega
              have hall : ∀ j, i ≤ j → fval nu₂ j = 0 := fun j hij =>
                Nat.eq_zero_of_le_zero ((hanti2 i j hij).trans hz.le)
              have heq_p : ∑ j ∈ Finset.range p, fval nu₂ j = T :=
                (Finset.sum_subset (Finset.range_mono (le_of_lt hip)) fun j _ hnot =>
                  hall j (not_lt.mp (by simpa using hnot))).symm.trans hpre.symm
              omega
            have hle1 : T + fval nu₁ i ≤ p := by
              rw [← hsum1]
              have h := Finset.sum_le_sum_of_subset (f := fval nu₁) (Finset.range_mono hip)
              rw [Finset.sum_range_succ] at h; exact h
            have hle2 : T + fval nu₂ i ≤ p := by
              rw [← hsum2]
              have h := Finset.sum_le_sum_of_subset (f := fval nu₂) (Finset.range_mono hip)
              rw [Finset.sum_range_succ, ← hpre] at h; exact h
            have hmem1 : (⟨T + fval nu₁ i - 1, by omega⟩ : Fin p) ∈ toSet nu₁ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hip, ?_⟩
              rw [Finset.sum_range_succ]; dsimp only; omega
            have hmem2 : (⟨T + fval nu₂ i - 1, by omega⟩ : Fin p) ∈ toSet nu₂ := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hip, ?_⟩
              rw [Finset.sum_range_succ, ← hpre]; dsimp only; omega
            rw [heq] at hmem1
            obtain ⟨r2, _, hr2⟩ := (Finset.mem_filter.mp hmem1).2
            dsimp only at hr2
            have hr2_ge : i ≤ r2 := by
              by_contra hlt; push Not at hlt
              have hle_T : ∑ j ∈ Finset.range (r2 + 1), fval nu₂ j ≤ T := by
                rw [hpre]
                exact Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
              omega
            have hle_21 : T + fval nu₂ i ≤ T + fval nu₁ i := by
              have h := Finset.sum_le_sum_of_subset (f := fval nu₂) (Finset.range_mono (Nat.add_le_add_right hr2_ge 1))
              rw [Finset.sum_range_succ, ← hpre] at h
              omega
            rw [← heq] at hmem2
            obtain ⟨r1, _, hr1⟩ := (Finset.mem_filter.mp hmem2).2
            dsimp only at hr1
            have hr1_ge : i ≤ r1 := by
              by_contra hlt; push Not at hlt
              have hle_T : ∑ j ∈ Finset.range (r1 + 1), fval nu₁ j ≤ T :=
                Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
              omega
            have hle_12 : T + fval nu₁ i ≤ T + fval nu₂ i := by
              have h := Finset.sum_le_sum_of_subset (f := fval nu₁) (Finset.range_mono (Nat.add_le_add_right hr1_ge 1))
              rw [Finset.sum_range_succ] at h
              omega
            omega
        · have h01 : fval nu₁ i = 0 := by
            by_contra hpos
            have hge1 : 1 ≤ fval nu₁ i := Nat.pos_of_ne_zero hpos
            have hgt : p + 1 ≤ ∑ j ∈ Finset.range (i + 1), fval nu₁ j := by
              calc p + 1 ≤ i + 1 := by omega
                _ = ∑ _j ∈ Finset.range (i + 1), 1 := by simp
                _ ≤ ∑ j ∈ Finset.range (i + 1), fval nu₁ j :=
                    Finset.sum_le_sum fun j hj => hge1.trans (hanti1 j i (by have := Finset.mem_range.mp hj; omega))
            have hle_p : ∑ j ∈ Finset.range p, fval nu₁ j ≤ p := hsum1.le
            have hzero_p : ∑ j ∈ Finset.range p, fval nu₁ j < ∑ j ∈ Finset.range (i + 1), fval nu₁ j := by omega
            have h1_lt : i + 1 < N := by by_contra hge; apply hpos; simp [fval, hge]
            have hsum_all : ∑ j ∈ Finset.range (N - 1), fval nu₁ j = p := by
              have hsum' := (Finset.mem_filter.mp h1).2.2.1
              have hp' := (Finset.mem_filter.mp h1).2.2.2
              have hnu0_le : (nu₁ z0).1 ≤ N := by
                calc (nu₁ z0).1 ≤ ∑ a : Fin N, (nu₁ a).1 :=
                      Finset.single_le_sum (f := fun a : Fin N => (nu₁ a).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
                  _ = N := hsum'
              have h1' : (nu₁ z0).1 + ∑ a ∈ Finset.univ.erase z0, (nu₁ a).1 = N := by
                rw [Finset.add_sum_erase Finset.univ (fun a : Fin N => (nu₁ a).1) (Finset.mem_univ z0)]
                exact hsum'
              have h2' : ∑ j ∈ Finset.range (N - 1), fval nu₁ j = ∑ a ∈ Finset.univ.erase z0, (nu₁ a).1 := by
                refine Finset.sum_bij (fun j hj => (⟨j + 1, by have := Finset.mem_range.mp hj; omega⟩ : Fin N))
                  ?_ ?_ ?_ ?_
                · intro j _; exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [z0]), Finset.mem_univ _⟩
                · intro j₁ _ j₂ _ h; have := congr_arg Fin.val h; dsimp only at this; omega
                · intro a ha
                  have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp ha).1)
                  exact ⟨a.1 - 1, Finset.mem_range.mpr (by have := a.2; omega), Fin.ext (by simp; omega)⟩
                · intro j hj; simp [fval, show j + 1 < N by have := Finset.mem_range.mp hj; omega]
              omega
            have hle_N : ∑ j ∈ Finset.range (i + 1), fval nu₁ j ≤ ∑ j ∈ Finset.range (N - 1), fval nu₁ j :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            omega
          have h02 : fval nu₂ i = 0 := by
            by_contra hpos
            have hge1 : 1 ≤ fval nu₂ i := Nat.pos_of_ne_zero hpos
            have hgt : p + 1 ≤ ∑ j ∈ Finset.range (i + 1), fval nu₂ j := by
              calc p + 1 ≤ i + 1 := by omega
                _ = ∑ _j ∈ Finset.range (i + 1), 1 := by simp
                _ ≤ ∑ j ∈ Finset.range (i + 1), fval nu₂ j :=
                    Finset.sum_le_sum fun j hj => hge1.trans (hanti2 j i (by have := Finset.mem_range.mp hj; omega))
            have h1_lt : i + 1 < N := by by_contra hge; apply hpos; simp [fval, hge]
            have hsum_all : ∑ j ∈ Finset.range (N - 1), fval nu₂ j = p := by
              have hsum' := (Finset.mem_filter.mp h2).2.2.1
              have hp' := (Finset.mem_filter.mp h2).2.2.2
              have hnu0_le : (nu₂ z0).1 ≤ N := by
                calc (nu₂ z0).1 ≤ ∑ a : Fin N, (nu₂ a).1 :=
                      Finset.single_le_sum (f := fun a : Fin N => (nu₂ a).1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)
                  _ = N := hsum'
              have h1' : (nu₂ z0).1 + ∑ a ∈ Finset.univ.erase z0, (nu₂ a).1 = N := by
                rw [Finset.add_sum_erase Finset.univ (fun a : Fin N => (nu₂ a).1) (Finset.mem_univ z0)]
                exact hsum'
              have h2' : ∑ j ∈ Finset.range (N - 1), fval nu₂ j = ∑ a ∈ Finset.univ.erase z0, (nu₂ a).1 := by
                refine Finset.sum_bij (fun j hj => (⟨j + 1, by have := Finset.mem_range.mp hj; omega⟩ : Fin N))
                  ?_ ?_ ?_ ?_
                · intro j _; exact Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [z0]), Finset.mem_univ _⟩
                · intro j₁ _ j₂ _ h; have := congr_arg Fin.val h; dsimp only at this; omega
                · intro a ha
                  have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne (Finset.mem_erase.mp ha).1)
                  exact ⟨a.1 - 1, Finset.mem_range.mpr (by have := a.2; omega), Fin.ext (by simp; omega)⟩
                · intro j hj; simp [fval, show j + 1 < N by have := Finset.mem_range.mp hj; omega]
              omega
            have hle_N : ∑ j ∈ Finset.range (i + 1), fval nu₂ j ≤ ∑ j ∈ Finset.range (N - 1), fval nu₂ j :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
            omega
          rw [h01, h02]
    funext a
    apply Fin.ext
    by_cases ha0 : a = z0
    · subst ha0
      have hs1 := (Finset.mem_filter.mp h1).2.2.1
      have hp1 := (Finset.mem_filter.mp h1).2.2.2
      have hs2 := (Finset.mem_filter.mp h2).2.2.1
      have hp2 := (Finset.mem_filter.mp h2).2.2.2
      have hle1 : (nu₁ z0).1 ≤ N :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)).trans hs1.le
      have hle2 : (nu₂ z0).1 ≤ N :=
        (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ z0)).trans hs2.le
      omega
    · have ha1 : 1 ≤ a.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne ha0)
      have hfe := hf_eq (a.1 - 1)
      have hlt : a.1 - 1 + 1 < N := by have := a.2; omega
      simp only [fval, hlt, ↓reduceDIte] at hfe
      have heqa : (⟨a.1 - 1 + 1, hlt⟩ : Fin N) = a := Fin.ext (by dsimp only; omega)
      rwa [heqa] at hfe
  calc S.card
      = (S.image toSet).card := (Finset.card_image_of_injOn (fun x hx y hy h => hinj x hx y hy h)).symm
    _ ≤ (Finset.univ : Finset (Finset (Fin p))).card := Finset.card_le_card (Finset.subset_univ _)
    _ = 2 ^ p := by rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]

private lemma finrank_iSup_finset_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} (s : Finset ι) (f : ι → Submodule ℝ E) :
    Module.finrank ℝ ↥(⨆ i ∈ s, f i) ≤ ∑ i ∈ s, Module.finrank ℝ ↥(f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    have hsup : (⨆ i ∈ insert a t, f i) = f a ⊔ (⨆ i ∈ t, f i) := Finset.iSup_insert a t f
    rw [hsup]
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (f a) (⨆ i ∈ t, f i)
    omega

lemma perm_orth_eigenspace_finrank_le (l k0 : ℕ) (lam : ℝ) :
    let N : ℕ := (l + 3) ^ 3
    let z0 : Fin N := ⟨0, by positivity⟩
    let Wset := Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
      (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
      (∑ a : Fin N, (nu a).1 = N) ∧ k0 < N - (nu z0).1)
    Module.finrank ℝ ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) ≤
      ∑ nu ∈ Wset,
        Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1)) *
          (N.choose (N - (nu z0).1) * multiCoeff (fun a => (nu a).1) z0) := by
  intro N z0 Wset
  let bO := stdOrthonormalBasis ℝ (VPermTorus l k0)ᗮ
  let Q : ESpace (Equiv.Perm (Torus l)) →ₗ[ℝ] (VPermTorus l k0)ᗮ :=
    { toFun := fun v => ∑ i, inner ℝ ((bO i : (VPermTorus l k0)ᗮ) : ESpace (Equiv.Perm (Torus l))) v • bO i
      map_add' := fun u v => by simp only [inner_add_right, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp only [inner_smul_right, RingHom.id_apply, smul_smul, Finset.smul_sum] }
  have hQ_self : ∀ x : (VPermTorus l k0)ᗮ, Q x.1 = x := by
    intro x
    change ∑ i, inner ℝ (bO i) x • bO i = x
    exact bO.sum_repr' x
  have hQ_kill : ∀ x ∈ VPermTorus l k0, Q x = 0 := by
    intro x hx
    change ∑ i, inner ℝ ((bO i : (VPermTorus l k0)ᗮ) : ESpace (Equiv.Perm (Torus l))) x • bO i = 0
    apply Finset.sum_eq_zero; intro i _
    have h0 : inner ℝ ((bO i : (VPermTorus l k0)ᗮ) : ESpace (Equiv.Perm (Torus l))) x = 0 :=
      Submodule.inner_left_of_mem_orthogonal hx (bO i).2
    rw [h0, zero_smul]
  have hinj_orth : Module.finrank ℝ ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) ≤
      Module.finrank ℝ ↥(Submodule.map Q (PermEigenspace l lam)) := by
    let incl : ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) →ₗ[ℝ]
        ↥(Submodule.map Q (PermEigenspace l lam)) :=
      { toFun := fun x => ⟨Q x.1, ⟨x.1, x.2.2, rfl⟩⟩
        map_add' := fun _ _ => by apply Subtype.ext; simp
        map_smul' := fun _ _ => by apply Subtype.ext; simp }
    have hinj : Function.Injective incl := by
      intro x y h
      apply Subtype.ext
      have hQ : Q x.1 = Q y.1 := congr_arg Subtype.val h
      have hx : Q x.1 = ⟨x.1, x.2.1⟩ := hQ_self ⟨x.1, x.2.1⟩
      have hy : Q y.1 = ⟨y.1, y.2.1⟩ := hQ_self ⟨y.1, y.2.1⟩
      exact congr_arg (Subtype.val : ↥(VPermTorus l k0)ᗮ → _) (hx.symm.trans (hQ.trans hy))
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hPerm_eq : PermEigenspace l lam = Submodule.map (P_bij l) (WordEigenspace l lam) := by
    ext f
    simp only [Submodule.mem_map]
    constructor
    · intro hf
      let T : ESpace (Word (Torus l) N) →ₗ[ℝ] ESpace (Word (Torus l) N) := HPermOp l
      have hT : T.IsSymmetric := HPermOp_isSymmetric l
      let b := hT.eigenvectorBasis rfl
      let μ := hT.eigenvalues rfl
      obtain ⟨v, rfl⟩ := P_bij_surjective l f
      let v_lam := ∑ i, if μ i = lam then inner ℝ (b i) v • (b i : ESpace (Word (Torus l) N)) else 0
      refine ⟨v_lam, ?_, ?_⟩
      · show ((HPermOp l - lam • LinearMap.id) : ESpace (Word (Torus l) ((l + 3) ^ 3)) →ₗ[ℝ] _) v_lam = 0
        simp only [v_lam, map_sum]
        apply Finset.sum_eq_zero; intro i _
        split_ifs with hi
        · simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
          have heig : HPermOp l (b i : ESpace (Word (Torus l) N)) = lam • (b i : ESpace (Word (Torus l) N)) := by
            rw [← hi]; have h0 := hT.apply_eigenvectorBasis rfl i
            simpa only [RCLike.ofReal_real_eq_id, id_eq] using h0
          rw [heig, sub_self, smul_zero]
        · exact map_zero _
      · have hv_eq : v = ∑ i, inner ℝ (b i) v • (b i : ESpace (Word (Torus l) N)) := (b.sum_repr' v).symm
        have hdiff : P_bij l v - P_bij l v_lam = 0 := by
          have hP_eig : ∀ i, torusGen l (permAct l) (P_bij l (b i : ESpace (Word (Torus l) N))) =
              μ i • P_bij l (b i : ESpace (Word (Torus l) N)) := by
            intro i
            rw [← P_bij_intertwines]
            have h0 : HPermOp l (b i : ESpace (Word (Torus l) N)) = μ i • (b i : ESpace (Word (Torus l) N)) := by
              simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.apply_eigenvectorBasis rfl i
            rw [h0, map_smul]
          have hf_eig : torusGen l (permAct l) (P_bij l v) = lam • P_bij l v := sub_eq_zero.mp hf
          have hzero : ∀ i, μ i ≠ lam → inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v) = 0 := by
            intro i hne
            have h1 : μ i * inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v) =
                lam * inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v) := by
              have hs := torusGen_isSymmetric l (permAct l) (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v)
              rw [hP_eig i, hf_eig, inner_smul_left, inner_smul_right, conj_trivial] at hs
              exact hs
            have h2 : (μ i - lam) * inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v) = 0 := by linarith
            exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne)
          have hnorm : inner ℝ (P_bij l v - P_bij l v_lam) (P_bij l v) = 0 := by
            rw [← map_sub]
            have hsub : v - v_lam = ∑ i, if μ i ≠ lam then inner ℝ (b i) v • (b i : ESpace (Word (Torus l) N)) else 0 := by
              conv_lhs => rw [hv_eq]
              dsimp only [v_lam]
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _
              by_cases hi : μ i = lam <;> simp [hi]
            rw [hsub, map_sum, sum_inner]
            apply Finset.sum_eq_zero; intro i _
            split_ifs with hi
            · rw [map_smul, inner_smul_left, conj_trivial, hzero i hi, mul_zero]
            · simp
          have horth2 : inner ℝ (P_bij l v - P_bij l v_lam) (P_bij l v_lam) = 0 := by
            have hsub : v - v_lam = ∑ i, if μ i ≠ lam then inner ℝ (b i) v • (b i : ESpace (Word (Torus l) N)) else 0 := by
              conv_lhs => rw [hv_eq]
              dsimp only [v_lam]
              rw [← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _
              by_cases hi : μ i = lam <;> simp [hi]
            have hvlam_eig : torusGen l (permAct l) (P_bij l v_lam) = lam • P_bij l v_lam := by
              rw [← P_bij_intertwines]
              have h1 : HPermOp l v_lam = lam • v_lam := by
                simp only [v_lam, map_sum, Finset.smul_sum]
                apply Finset.sum_congr rfl; intro i _
                split_ifs with hi
                · have h0 : HPermOp l (b i : ESpace (Word (Torus l) N)) = μ i • (b i : ESpace (Word (Torus l) N)) := by
                    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hT.apply_eigenvectorBasis rfl i
                  rw [map_smul, h0, hi, smul_comm]
                · simp
              rw [h1, map_smul]
            rw [← map_sub, hsub, map_sum, sum_inner]
            apply Finset.sum_eq_zero; intro i _
            split_ifs with hi
            · rw [map_smul, inner_smul_left, conj_trivial]
              have h1 : μ i * inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v_lam) =
                  lam * inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v_lam) := by
                have hs := torusGen_isSymmetric l (permAct l) (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v_lam)
                rw [hP_eig i, hvlam_eig, inner_smul_left, inner_smul_right, conj_trivial] at hs
                exact hs
              have h2 : (μ i - lam) * inner ℝ (P_bij l (b i : ESpace (Word (Torus l) N))) (P_bij l v_lam) = 0 := by linarith
              rw [(mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hi), mul_zero]
            · simp
          have hsq : inner ℝ (P_bij l v - P_bij l v_lam) (P_bij l v - P_bij l v_lam) = 0 := by
            rw [inner_sub_right, hnorm, horth2, sub_self]
          exact inner_self_eq_zero.mp hsq
        exact (sub_eq_zero.mp hdiff).symm
    · rintro ⟨v, hv, rfl⟩
      show ((torusGen l (permAct l) - lam • LinearMap.id) : ESpace (Equiv.Perm (Torus l)) →ₗ[ℝ] _) (P_bij l v) = 0
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      have hv' : HPermOp l v = lam • v := sub_eq_zero.mp hv
      rw [← P_bij_intertwines, hv', map_smul, sub_self]
  let fsub (nu : Fin N → Fin (N + 1)) : Submodule ℝ (VPermTorus l k0)ᗮ :=
    ⨆ (v : TopSpace l lam (fun a => (nu a).1)), Submodule.map (Q.comp (P_bij l)) (OrbitSpan l v.1)
  have hQ_le : Submodule.map Q (PermEigenspace l lam) ≤ ⨆ nu ∈ Wset, fsub nu := by
    rw [hPerm_eq, ← Submodule.map_comp, eigenspace_eq_iSup_orbitSpan, Submodule.map_iSup]
    refine iSup_le fun nu => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun v => ?_
    by_cases hv0 : v.1 = 0
    · have hbot : OrbitSpan l v.1 = ⊥ := by
        unfold OrbitSpan
        rw [hv0, eq_bot_iff, Submodule.span_le]
        rintro _ ⟨g, rfl⟩; simp
      rw [hbot, Submodule.map_bot]; exact bot_le
    · have hsum_nu : ∑ a : Fin N, nu a = N := by
        have hex : ∃ w : Word (Torus l) N, v.1.ofLp w ≠ 0 := by
          by_contra h0; push Not at h0; exact hv0 (by ext w; exact h0 w)
        obtain ⟨w, hw⟩ := hex
        have hcc : colorCount w = nu := by by_contra hne; exact hw (v.2.2.1 w hne)
        have h1 := sum_colorCount w
        have hcard : Fintype.card (Torus l) = N := by simp [Torus, N]
        rw [hcc, hcard] at h1; exact h1
      have hanti : ∀ a b : Fin N, a < b → nu b ≤ nu a :=
        fun a b hab => topVec_monotone v.2.2 hv0 hab
      by_cases hpk : N - nu z0 ≤ k0
      · have hle_V : Submodule.map (P_bij l) (OrbitSpan l v.1) ≤ VPermTorus l k0 := by
          refine (P_bij_OrbitSpan_bound l nu hsum_nu v.2.2.1).1.trans ?_
          apply Submodule.span_mono
          rintro f ⟨S, hSc, hf⟩; exact ⟨S, hSc.trans hpk, hf⟩
        have hzero : Submodule.map (Q.comp (P_bij l)) (OrbitSpan l v.1) = ⊥ := by
          rw [Submodule.map_comp, eq_bot_iff]
          rintro _ ⟨x, hx, rfl⟩
          exact hQ_kill x (hle_V hx)
        rw [hzero]; exact bot_le
      · have hlt_N : ∀ a : Fin N, nu a < N + 1 := fun a => by
          have hle : nu a ≤ N := by rw [← hsum_nu]; exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
          omega
        let nuF : Fin N → Fin (N + 1) := fun a => ⟨nu a, hlt_N a⟩
        have hnuF_mem : nuF ∈ Wset :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hanti, hsum_nu, not_le.mp hpk⟩
        refine le_iSup₂_of_le nuF hnuF_mem ?_
        exact le_iSup_of_le v le_rfl
  have hfsub_le : ∀ nu ∈ Wset,
      Module.finrank ℝ ↥(fsub nu) ≤
        Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1)) *
          (N.choose (N - (nu z0).1) * multiCoeff (fun a => (nu a).1) z0) := by
    intro nu hnu
    have hsum_nu : ∑ a : Fin N, (nu a).1 = N := (Finset.mem_filter.mp hnu).2.2.1
    let b := Module.finBasis ℝ (TopSpace l lam (fun a => (nu a).1))
    have hspan_b : fsub nu ≤ ⨆ i : Fin (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1))),
        Submodule.map (Q.comp (P_bij l)) (OrbitSpan l (b i).1) := by
      refine iSup_le fun v => ?_
      have hv_eq : v = ∑ i, (b.repr v i) • b i := (b.sum_repr v).symm
      rintro _ ⟨u, hu, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
      · rintro _ ⟨g, rfl⟩
        have hv1 : v.1 = ∑ i, (b.repr v i) • (b i).1 := by
          have h := congr_arg Subtype.val hv_eq
          rw [Submodule.coe_sum] at h
          exact h
        rw [hv1, map_sum, map_sum]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [map_smul, map_smul]
        refine Submodule.smul_mem _ _ ?_
        refine Submodule.mem_iSup_of_mem i ?_
        exact ⟨tenAct l g (b i).1, Submodule.subset_span ⟨g, rfl⟩, rfl⟩
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
      · intro c x _ hx; rw [map_smul]; exact Submodule.smul_mem _ c hx
    have h1 := Submodule.finrank_mono hspan_b
    have h2 : Module.finrank ℝ ↥(⨆ i ∈ (Finset.univ : Finset (Fin (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1))))),
        Submodule.map (Q.comp (P_bij l)) (OrbitSpan l (b i).1)) ≤
        ∑ i : Fin (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1))),
          Module.finrank ℝ ↥(Submodule.map (Q.comp (P_bij l)) (OrbitSpan l (b i).1)) :=
      finrank_iSup_finset_le Finset.univ _
    have h2' : (⨆ i : Fin (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1))),
        Submodule.map (Q.comp (P_bij l)) (OrbitSpan l (b i).1)) =
        ⨆ i ∈ (Finset.univ : Finset _), Submodule.map (Q.comp (P_bij l)) (OrbitSpan l (b i).1) := by
      simp
    rw [h2'] at h1
    have h3 : ∑ i : Fin (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1))),
        Module.finrank ℝ ↥(Submodule.map (Q.comp (P_bij l)) (OrbitSpan l (b i).1)) ≤
        ∑ _i : Fin (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1))),
          (N.choose (N - (nu z0).1) * multiCoeff (fun a => (nu a).1) z0) := by
      apply Finset.sum_le_sum; intro i _
      rw [Submodule.map_comp]
      have hQ_le' : Module.finrank ℝ ↥(Submodule.map Q (Submodule.map (P_bij l) (OrbitSpan l (b i).1))) ≤
          Module.finrank ℝ ↥(Submodule.map (P_bij l) (OrbitSpan l (b i).1)) :=
        Submodule.finrank_map_le Q _
      exact hQ_le'.trans (P_bij_OrbitSpan_bound l (fun a => (nu a).1) hsum_nu (b i).2.2.1).2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h3
    exact h1.trans (h2.trans h3)
  exact hinj_orth.trans ((Submodule.finrank_mono hQ_le).trans
    ((finrank_iSup_finset_le Wset fsub).trans (Finset.sum_le_sum hfsub_le)))

theorem large_p_tail_bound (l k0 : ℕ) {t : ℝ}
    (ht : 2 * (((l : ℝ) + 3) ^ 2) ≤ 2 * t) :
    let N : ℕ := (l + 3) ^ 3
    let R : ℝ := (l : ℝ) + 3
    let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
    let c_l : ℝ := (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * gap
    subTrace l (permAct l) (2 * t) (VPermTorus l k0)ᗮ ≤
      ∑ p ∈ Finset.Icc (k0 + 1) N,
        (N.choose p : ℝ) *
          Real.exp (1100 * (p : ℝ) -
            (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) := by
  intro N R gap c_l
  let z0 : Fin N := ⟨0, by positivity⟩
  have hW_inv : ∀ v ∈ (VPermTorus l k0)ᗮ, torusGen l (permAct l) v ∈ (VPermTorus l k0)ᗮ :=
    torusGen_preserves_orth l (permAct l) (VPermTorus_torusGen_inv l k0)
  let TW : (VPermTorus l k0)ᗮ →ₗ[ℝ] (VPermTorus l k0)ᗮ :=
    (torusGen l (permAct l)).restrict (fun x hx => hW_inv x hx)
  have hTW : TW.IsSymmetric := fun x y => torusGen_isSymmetric l (permAct l) x.1 y.1
  let μ := hTW.eigenvalues rfl
  let L : Finset ℝ := Finset.univ.image μ
  have htr_L : subTrace l (permAct l) (2 * t) (VPermTorus l k0)ᗮ ≤
      ∑ lam ∈ L, Real.exp (-(2 * t) * lam) *
        (Module.finrank ℝ ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) : ℝ) := by
    rw [subTrace_eq_sum_eig l (permAct l) (2 * t) hW_inv]
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := L) (g := μ)
      (fun i _ => Finset.mem_image_of_mem μ (Finset.mem_univ i))]
    apply Finset.sum_le_sum; intro lam _
    have hconst : ∑ i ∈ Finset.univ.filter (fun i => μ i = lam), Real.exp (-(2 * t) * μ i) =
        ((Finset.univ.filter fun i => μ i = lam).card : ℝ) * Real.exp (-(2 * t) * lam) := by
      have hc : ∀ i ∈ Finset.univ.filter (fun i => μ i = lam),
          Real.exp (-(2 * t) * μ i) = Real.exp (-(2 * t) * lam) := by
        intro i hi; rw [(Finset.mem_filter.mp hi).2]
      rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
    rw [hconst, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    have hcard_le : (Finset.univ.filter fun i => μ i = lam).card ≤
        Module.finrank ℝ ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) := by
      let b := hTW.eigenvectorBasis rfl
      let S_lam := Finset.univ.filter fun i => μ i = lam
      let f : S_lam → ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) := fun i =>
        ⟨(b i.1 : (VPermTorus l k0)ᗮ).1, (b i.1).2, by
          show ((torusGen l (permAct l) - lam • LinearMap.id) : ESpace (Equiv.Perm (Torus l)) →ₗ[ℝ] _)
            (b i.1 : (VPermTorus l k0)ᗮ).1 = 0
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
          have heig : torusGen l (permAct l) (b i.1 : (VPermTorus l k0)ᗮ).1 =
              μ i.1 • (b i.1 : (VPermTorus l k0)ᗮ).1 :=
            congr_arg Subtype.val (hTW.apply_eigenvectorBasis rfl i.1)
          rw [heig, (Finset.mem_filter.mp i.2).2, sub_self]⟩
      have hli : LinearIndependent ℝ f := by
        have horth : Orthonormal ℝ f := by
          constructor
          · intro i; change ‖(b i.1 : (VPermTorus l k0)ᗮ)‖ = 1; exact b.orthonormal.1 i.1
          · intro i j hij
            change inner ℝ (b i.1) (b j.1) = 0
            exact b.orthonormal.2 (fun h => hij (Subtype.ext h))
        exact horth.linearIndependent
      have h1 := hli.fintype_card_le_finrank
      rw [Fintype.card_coe] at h1
      exact h1
    exact_mod_cast hcard_le
  let Wset := Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
    (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
    (∑ a : Fin N, (nu a).1 = N) ∧ k0 < N - (nu z0).1)
  have hstep1 : subTrace l (permAct l) (2 * t) (VPermTorus l k0)ᗮ ≤
      ∑ nu ∈ Wset, (N.choose (N - (nu z0).1) : ℝ) * (multiCoeff (fun a => (nu a).1) z0 : ℝ) *
        ∑ lam ∈ L, Real.exp (-(2 * t) * lam) *
          (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1)) : ℝ) := by
    refine htr_L.trans ?_
    have h1 : ∑ lam ∈ L, Real.exp (-(2 * t) * lam) *
        (Module.finrank ℝ ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) : ℝ) ≤
        ∑ lam ∈ L, Real.exp (-(2 * t) * lam) *
          ∑ nu ∈ Wset, (Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1)) : ℝ) *
            ((N.choose (N - (nu z0).1) : ℝ) * (multiCoeff (fun a => (nu a).1) z0 : ℝ)) := by
      apply Finset.sum_le_sum; intro lam _
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hle := perm_orth_eigenspace_finrank_le l k0 lam
      have hcast : (Module.finrank ℝ ↥((VPermTorus l k0)ᗮ ⊓ PermEigenspace l lam) : ℝ) ≤
          ((∑ nu ∈ Wset, Module.finrank ℝ ↥(TopSpace l lam (fun a => (nu a).1)) *
            (N.choose (N - (nu z0).1) * multiCoeff (fun a => (nu a).1) z0) : ℕ) : ℝ) := by
        exact_mod_cast hle
      simpa [Nat.cast_sum, Nat.cast_mul] using hcast
    refine h1.trans (le_of_eq ?_)
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro nu _
    apply Finset.sum_congr rfl; intro lam _; ring
  have hnu_bd : ∀ nu ∈ Wset,
      let p : ℕ := N - (nu z0).1
      (multiCoeff (fun a => (nu a).1) z0 : ℝ) *
        ∑ lam ∈ L, Real.exp (-(2 * t) * lam) *
          (Module.finrank ℝ (TopSpace l lam (fun a => (nu a).1)) : ℝ) ≤
        Real.exp (1099 * (p : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) := by
    intro nu hnu p
    let nuN : Fin N → ℕ := fun a => (nu a).1
    have hsum_nu : ∑ a : Fin N, nuN a = N := (Finset.mem_filter.mp hnu).2.2.1
    have hp1 : 1 ≤ p := by have := (Finset.mem_filter.mp hnu).2.2.2; omega
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
    let L_act := L.filter fun lam => 0 < Module.finrank ℝ (TopSpace l lam nuN)
    by_cases hL_empty : L_act = ∅
    · have hzero : ∑ lam ∈ L, Real.exp (-(2 * t) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ) = 0 := by
        apply Finset.sum_eq_zero; intro lam hlam
        have hnot : lam ∉ L_act := by rw [hL_empty]; simp
        have h0 : Module.finrank ℝ (TopSpace l lam nuN) = 0 := by
          simp only [L_act, Finset.mem_filter, hlam, true_and, not_lt, Nat.le_zero] at hnot
          exact hnot
        simp [h0]
      rw [hzero, mul_zero]
      exact (Real.exp_pos _).le
    · have hL_ne : L_act.Nonempty := Finset.nonempty_iff_ne_empty.mpr hL_empty
      let lam0 := L_act.min' hL_ne
      have hlam0_mem := Finset.mem_filter.mp (Finset.min'_mem L_act hL_ne)
      have hlam0_ne_bot : TopSpace l lam0 nuN ≠ ⊥ := by
        intro hbot; have := hlam0_mem.2; rw [hbot, finrank_bot] at this; omega
      obtain ⟨v0, hv0_mem, hv0_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam0_ne_bot
      have hv0_eig : HPermOp l v0 = lam0 • v0 := sub_eq_zero.mp hv0_mem.1
      have hv0_pos : 0 < ‖v0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0_ne)
      have hE0 : torusEnergy l v0 = lam0 * ‖v0‖ ^ 2 := by
        rw [← inner_HPermOp_eq_torusEnergy, hv0_eig, inner_smul_right, real_inner_self_eq_norm_sq]
      have hlam0_ge : c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) ≤ lam0 := by
        have hlb := topVec_energy_lower_bound l hv0_mem.2 hv0_ne
        dsimp only at hlb
        rw [inner_HPermOp_eq_torusEnergy, hE0] at hlb
        exact le_of_mul_le_mul_right hlb hv0_pos
      let u0 : ℝ := max 1 (R ^ 2 * lam0 / (p : ℝ))
      have hu0_ge1 : 1 ≤ u0 := le_max_left _ _
      have hE0_le : torusEnergy l v0 ≤ u0 * (p : ℝ) / (R ^ 2) * ‖v0‖ ^ 2 := by
        rw [hE0]
        refine mul_le_mul_of_nonneg_right ?_ hv0_pos.le
        have h1 : R ^ 2 * lam0 / (p : ℝ) ≤ u0 := le_max_right _ _
        have hR2 : (0 : ℝ) < R ^ 2 := by dsimp [R]; positivity
        rw [le_div_iff₀ hR2]
        have h2 := (div_le_iff₀ hp_pos).mp h1
        linarith
      have hmc_bd : (multiCoeff nuN z0 : ℝ) ≤ Real.exp (60 * (p : ℝ) * (1 + Real.log u0)) :=
        topVec_multiCoeff_bound l hv0_mem.2 hv0_ne hu0_ge1 hE0_le
      have hlog_u0 : 120 * Real.log u0 ≤ (1 / 2) * u0 + 800 := by
        have hu_pos : 0 < u0 := by linarith
        have h1 : Real.log (u0 / 240) ≤ u0 / 240 - 1 := Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hu_pos.ne' (by norm_num)] at h1
        have hlog240 : Real.log (240 : ℝ) ≤ 6 := by
          have h240 : (240 : ℝ) ≤ 2 ^ (8 : ℕ) := by norm_num
          have h2 := Real.log_le_log (by norm_num) h240
          rw [Real.log_pow] at h2; push_cast at h2
          linarith [Real.log_two_lt_d9]
        linarith
      have hu0_le : u0 ≤ 1 + R ^ 2 * lam0 / (p : ℝ) := by
        have hlam0_nn : 0 ≤ lam0 := by
          have hnn := torusEnergy_nonneg l v0
          rw [hE0] at hnn; exact nonneg_of_mul_nonneg_left hnn hv0_pos
        dsimp only [u0]
        exact max_le (by linarith [show 0 ≤ R ^ 2 * lam0 / (p : ℝ) by positivity]) (by linarith)
      have hmc_sq_exp : (multiCoeff nuN z0 : ℝ) ^ 2 * Real.exp (-(R ^ 2) * lam0) ≤
          Real.exp (1000 * (p : ℝ)) := by
        have hsq : (multiCoeff nuN z0 : ℝ) ^ 2 ≤ Real.exp (120 * (p : ℝ) * (1 + Real.log u0)) := by
          have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hmc_bd 2
          rwa [← Real.exp_nat_mul, show (2 : ℕ) * (60 * (p : ℝ) * (1 + Real.log u0)) =
            120 * (p : ℝ) * (1 + Real.log u0) by push_cast; ring] at h1
        have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(R ^ 2) * lam0)).le
        rw [← Real.exp_add] at hmul
        refine hmul.trans (Real.exp_le_exp.mpr ?_)
        have hup : (p : ℝ) * u0 ≤ (p : ℝ) + R ^ 2 * lam0 := by
          have h1 := mul_le_mul_of_nonneg_left hu0_le hp_pos.le
          have h2 : (p : ℝ) * (1 + R ^ 2 * lam0 / (p : ℝ)) = (p : ℝ) + R ^ 2 * lam0 := by field_simp
          linarith
        nlinarith
      have hRsq_sum : ∑ lam ∈ L_act, Real.exp (-(R ^ 2) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ) ≤
          (multiCoeff nuN z0 : ℝ) * (3000 : ℝ) ^ p := by
        have hWnu_inv : ∀ w ∈ WeightSpace (Torus l) N nuN,
            torusGen l (wordAction (Torus l) N) w ∈ WeightSpace (Torus l) N nuN := by
          intro w hw
          rw [← HPermOp_eq_torusGen]
          unfold HPermOp; simp only [LinearMap.sum_apply]
          refine Submodule.sum_mem _ fun e _ => ?_
          simp only [swapFormOp, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hw (actOp_preserves_WeightSpace nuN _ w hw))
        let Tnu : WeightSpace (Torus l) N nuN →ₗ[ℝ] WeightSpace (Torus l) N nuN :=
          (torusGen l (wordAction (Torus l) N)).restrict (fun x hx => hWnu_inv x hx)
        have hTnu : Tnu.IsSymmetric := fun x y => torusGen_isSymmetric l (wordAction (Torus l) N) x.1 y.1
        let bnu := hTnu.eigenvectorBasis rfl
        let μnu := hTnu.eigenvalues rfl
        have htr_nu := subTrace_weightSpace_Rsq_le l nuN hsum_nu
        dsimp only at htr_nu
        rw [subTrace_eq_sum_eig l (wordAction (Torus l) N) (R ^ 2) hWnu_inv] at htr_nu
        have hcard_each : ∀ lam ∈ L_act,
            Module.finrank ℝ (TopSpace l lam nuN) ≤ (Finset.univ.filter fun i => μnu i = lam).card := by
          intro lam _
          let E_nu := LinearMap.ker (Tnu - lam • LinearMap.id)
          have hle_Enu : Module.finrank ℝ ↥(TopSpace l lam nuN) ≤ Module.finrank ℝ ↥E_nu := by
            let f : TopSpace l lam nuN →ₗ[ℝ] E_nu :=
              { toFun := fun x => ⟨⟨x.1, x.2.2.1⟩, by
                  show ((Tnu - lam • LinearMap.id) : ↥(WeightSpace (Torus l) N nuN) →ₗ[ℝ] _) ⟨x.1, x.2.2.1⟩ = 0
                  apply Subtype.ext
                  show torusGen l (wordAction (Torus l) N) x.1 - lam • x.1 = 0
                  rw [← HPermOp_eq_torusGen]
                  exact x.2.1⟩
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            exact LinearMap.finrank_le_finrank_of_injective (f := f) fun x y h => by
              have h1 : (f x).1 = (f y).1 := congr_arg Subtype.val h
              have h2 : (f x).1.1 = (f y).1.1 := congr_arg Subtype.val h1
              exact Subtype.ext h2
          have hEnu_le : Module.finrank ℝ ↥E_nu ≤ (Finset.univ.filter fun i => μnu i = lam).card := by
            let S_lam := Finset.univ.filter fun i => μnu i = lam
            let Lmap : (S_lam → ℝ) →ₗ[ℝ] ↥(WeightSpace (Torus l) N nuN) :=
              { toFun := fun c => ∑ i : S_lam, c i • bnu i.1
                map_add' := fun c₁ c₂ => by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
                map_smul' := fun r c => by
                  simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_smul, Finset.smul_sum] }
            have hsub : E_nu ≤ LinearMap.range Lmap := by
              intro x hx
              have hx_eig : Tnu x = lam • x := sub_eq_zero.mp hx
              have hx_eq : x = ∑ i, inner ℝ (bnu i) x • bnu i := (bnu.sum_repr' x).symm
              refine ⟨fun i => inner ℝ (bnu i.1) x, ?_⟩
              dsimp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk]
              rw [Finset.sum_coe_sort S_lam (fun i => inner ℝ (bnu i) x • bnu i)]
              conv_rhs => rw [hx_eq]
              symm
              refine (Finset.sum_subset (Finset.subset_univ S_lam) fun i _ hi => ?_).symm
              have hne : μnu i ≠ lam := by simpa [S_lam] using hi
              have h0 : inner ℝ (bnu i) x = 0 := by
                have h1 : μnu i * inner ℝ (bnu i) x = lam * inner ℝ (bnu i) x := by
                  have hs := hTnu (bnu i) x
                  have hbi : Tnu (bnu i) = μnu i • bnu i := by
                    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hTnu.apply_eigenvectorBasis rfl i
                  rw [hbi, hx_eig] at hs
                  have hL : inner ℝ (μnu i • bnu i) x = μnu i * inner ℝ (bnu i) x :=
                    real_inner_smul_left (bnu i) x (μnu i)
                  have hR : inner ℝ (bnu i) (lam • x) = lam * inner ℝ (bnu i) x :=
                    real_inner_smul_right (bnu i) x lam
                  linarith
                exact (mul_eq_zero.mp (by linarith)).resolve_left (sub_ne_zero.mpr hne)
              rw [h0, zero_smul]
            have h1 := Submodule.finrank_mono hsub
            have h2 := LinearMap.finrank_range_le Lmap
            have h3 : Module.finrank ℝ (S_lam → ℝ) = S_lam.card := by
              rw [Module.finrank_pi, Fintype.card_coe]
            exact h1.trans (h2.trans h3.le)
          exact hle_Enu.trans hEnu_le
        have hsum_le : ∑ lam ∈ L_act, Real.exp (-(R ^ 2) * lam) * (Module.finrank ℝ ↥(TopSpace l lam nuN) : ℝ) ≤
            ∑ i, Real.exp (-(R ^ 2) * μnu i) := by
          have h1 : ∑ lam ∈ L_act, Real.exp (-(R ^ 2) * lam) * (Module.finrank ℝ ↥(TopSpace l lam nuN) : ℝ) ≤
              ∑ lam ∈ L_act, ∑ i ∈ Finset.univ.filter (fun i => μnu i = lam), Real.exp (-(R ^ 2) * μnu i) := by
            apply Finset.sum_le_sum; intro lam hlam
            have hconst : ∑ i ∈ Finset.univ.filter (fun i => μnu i = lam), Real.exp (-(R ^ 2) * μnu i) =
                Real.exp (-(R ^ 2) * lam) * ((Finset.univ.filter fun i => μnu i = lam).card : ℝ) := by
              have hc : ∀ i ∈ Finset.univ.filter (fun i => μnu i = lam),
                  Real.exp (-(R ^ 2) * μnu i) = Real.exp (-(R ^ 2) * lam) := by
                intro i hi; rw [(Finset.mem_filter.mp hi).2]
              rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul, mul_comm]
            rw [hconst]
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard_each lam hlam) (Real.exp_pos _).le
          refine h1.trans ?_
          rw [← Finset.sum_biUnion]
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
          · intro lam₁ _ lam₂ _ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]
            intro i h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
        exact hsum_le.trans htr_nu
      have hsum_split : ∑ lam ∈ L, Real.exp (-(2 * t) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ) =
          ∑ lam ∈ L_act, Real.exp (-(2 * t) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ) := by
        symm
        exact Finset.sum_subset (Finset.filter_subset _ _) fun lam hlam hnot => by
          have h0 : Module.finrank ℝ (TopSpace l lam nuN) = 0 := by
            simp only [L_act, Finset.mem_filter, hlam, true_and, not_lt, Nat.le_zero] at hnot
            exact hnot
          simp [h0]
      rw [hsum_split]
      have hfactor : ∀ lam ∈ L_act,
          Real.exp (-(2 * t) * lam) ≤
            Real.exp (-(2 * t - 2 * R ^ 2) * (c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) *
              Real.exp (-(R ^ 2) * lam0) * Real.exp (-(R ^ 2) * lam) := by
        intro lam hlam
        rw [← Real.exp_add, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hlam_ge0 : lam0 ≤ lam := Finset.min'_le L_act lam hlam
        have hlam_ge_e : c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) ≤ lam :=
          hlam0_ge.trans hlam_ge0
        have hdt_nn : 0 ≤ 2 * t - 2 * R ^ 2 := by dsimp [R]; linarith
        nlinarith [sq_nonneg R]
      have hsum_le2 : ∑ lam ∈ L_act, Real.exp (-(2 * t) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ) ≤
          Real.exp (-(2 * t - 2 * R ^ 2) * (c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) *
            Real.exp (-(R ^ 2) * lam0) *
              ∑ lam ∈ L_act, Real.exp (-(R ^ 2) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum; intro lam hlam
        have h1 := mul_le_mul_of_nonneg_right (hfactor lam hlam)
          (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (TopSpace l lam nuN)))
        linarith
      have h3000 : (3000 : ℝ) ^ p ≤ Real.exp (9 * (p : ℝ)) := by
        have h1 : (3000 : ℝ) ≤ Real.exp 9 := by
          have h25 : (2.5 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
          have h4 : (2.5 : ℝ) ^ (9 : ℕ) ≤ Real.exp 1 ^ (9 : ℕ) := pow_le_pow_left₀ (by norm_num) h25 9
          rw [← Real.exp_nat_mul] at h4
          norm_num at h4; linarith
        have h2 := pow_le_pow_left₀ (by norm_num) h1 p
        rwa [← Real.exp_nat_mul, mul_comm (p : ℝ) 9] at h2
      calc (multiCoeff nuN z0 : ℝ) *
            ∑ lam ∈ L_act, Real.exp (-(2 * t) * lam) * (Module.finrank ℝ (TopSpace l lam nuN) : ℝ)
          ≤ (multiCoeff nuN z0 : ℝ) *
              (Real.exp (-(2 * t - 2 * R ^ 2) * (c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) *
                Real.exp (-(R ^ 2) * lam0) * ((multiCoeff nuN z0 : ℝ) * (3000 : ℝ) ^ p)) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
              exact hsum_le2.trans (mul_le_mul_of_nonneg_left hRsq_sum (by positivity))
        _ = Real.exp (-(2 * t - 2 * R ^ 2) * (c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) *
              ((multiCoeff nuN z0 : ℝ) ^ 2 * Real.exp (-(R ^ 2) * lam0)) * (3000 : ℝ) ^ p := by ring
        _ ≤ Real.exp (-(2 * t - 2 * R ^ 2) * (c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) *
              Real.exp (1000 * (p : ℝ)) * Real.exp (9 * (p : ℝ)) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hmc_sq_exp (Real.exp_pos _).le) h3000 (by positivity) (by positivity)
        _ ≤ Real.exp (1099 * (p : ℝ) -
              (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) := by
              rw [← Real.exp_add, ← Real.exp_add]
              apply Real.exp_le_exp.mpr; linarith
  have hstep2 : subTrace l (permAct l) (2 * t) (VPermTorus l k0)ᗮ ≤
      ∑ nu ∈ Wset, (N.choose (N - (nu z0).1) : ℝ) *
        Real.exp (1099 * ((N - (nu z0).1 : ℕ) : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l *
            max (((N - (nu z0).1 : ℕ) : ℝ) / 2) (((N - (nu z0).1 : ℕ) : ℝ) * (1 - ((N - (nu z0).1 : ℕ) : ℝ) / (N : ℝ)))) := by
    refine hstep1.trans (Finset.sum_le_sum fun nu hnu => ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hnu_bd nu hnu) (Nat.cast_nonneg _)
  refine hstep2.trans ?_
  have hmaps : ∀ nu ∈ Wset, N - (nu z0).1 ∈ Finset.Icc (k0 + 1) N := by
    intro nu hnu
    have hgt : k0 < N - (nu z0).1 := (Finset.mem_filter.mp hnu).2.2.2
    exact Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le N _⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum; intro p _
  have hconst : ∀ nu ∈ Wset.filter (fun nu => N - (nu z0).1 = p),
      (N.choose (N - (nu z0).1) : ℝ) *
        Real.exp (1099 * ((N - (nu z0).1 : ℕ) : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l *
            max (((N - (nu z0).1 : ℕ) : ℝ) / 2) (((N - (nu z0).1 : ℕ) : ℝ) * (1 - ((N - (nu z0).1 : ℕ) : ℝ) / (N : ℝ)))) =
      (N.choose p : ℝ) *
        Real.exp (1099 * (p : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) := by
    intro nu hnu; rw [(Finset.mem_filter.mp hnu).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : (Wset.filter fun nu => N - (nu z0).1 = p).card ≤ 2 ^ p := by
    have hsub : Wset.filter (fun nu => N - (nu z0).1 = p) ⊆
        Finset.univ.filter (fun nu : Fin N → Fin (N + 1) =>
          (∀ a b : Fin N, a < b → (nu b).1 ≤ (nu a).1) ∧
          (∑ a : Fin N, (nu a).1 = N) ∧ (N - (nu z0).1 = p)) := by
      intro nu hnu
      have h1 := Finset.mem_filter.mp hnu
      have h2 := Finset.mem_filter.mp h1.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2.2.1, h2.2.2.1, h1.2⟩
    exact (Finset.card_le_card hsub).trans (card_antitone_weights_le N p (Nat.one_le_pow 3 (l + 3) (by omega)))
  have h2p : ((Wset.filter fun nu => N - (nu z0).1 = p).card : ℝ) ≤ Real.exp (p : ℝ) := by
    have h1 : ((Wset.filter fun nu => N - (nu z0).1 = p).card : ℝ) ≤ (2 : ℝ) ^ p := by
      exact_mod_cast hcard_le
    have h2 : (2 : ℝ) ^ p ≤ Real.exp 1 ^ p :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) p
    rw [← Real.exp_nat_mul, mul_one] at h2
    exact h1.trans h2
  calc ((Wset.filter fun nu => N - (nu z0).1 = p).card : ℝ) *
        ((N.choose p : ℝ) *
          Real.exp (1099 * (p : ℝ) -
            (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))))
      ≤ Real.exp (p : ℝ) *
          ((N.choose p : ℝ) *
            Real.exp (1099 * (p : ℝ) -
              (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) :=
        mul_le_mul_of_nonneg_right h2p (by positivity)
    _ = (N.choose p : ℝ) *
          Real.exp (1100 * (p : ℝ) -
            (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) := by
        rw [← mul_assoc, mul_comm (Real.exp (p : ℝ)), mul_assoc, ← Real.exp_add]
        congr 2; ring

private lemma tendsto_log_div_rpow_zero {r : ℝ} (hr : 0 < r) :
    Filter.Tendsto (fun x : ℝ => Real.log x / x ^ r) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ => (2 / r) * x ^ (-(r / 2))) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ => x ^ (-(r / 2))) Filter.atTop (nhds 0) :=
      tendsto_rpow_neg_atTop (half_pos hr)
    simpa using h0.const_mul (2 / r)
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_nonneg (Real.log_nonneg hx) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
    have hx_pos : 0 < x := by linarith
    have hlog : Real.log x ≤ (2 / r) * x ^ (r / 2) := by
      have hsub : Real.log (x ^ (r / 2)) ≤ x ^ (r / 2) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
      rw [Real.log_rpow hx_pos] at hsub
      have h2r : 0 < 2 / r := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsub h2r.le
      have hcancel : (2 / r) * (r / 2 * Real.log x) = Real.log x := by field_simp
      linarith
    have hdiv := div_le_div_of_nonneg_right hlog (Real.rpow_pos_of_pos hx_pos r).le
    have hrew : (2 / r) * x ^ (r / 2) / x ^ r = (2 / r) * x ^ (-(r / 2)) := by
      rw [mul_div_assoc, ← Real.rpow_sub hx_pos]
      congr 2; ring
    rwa [hrew] at hdiv

theorem large_p_tail_eventually_lt (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k0 : ℕ, ∀ᶠ (l : ℕ) in Filter.atTop,
      let R : ℝ := (l : ℝ) + 3
      let N : ℕ := (l + 3) ^ 3
      let gap : ℝ := 1 - Real.cos (2 * Real.pi / R)
      let t : ℝ := (Real.log (N : ℝ) + 2 * a) / (2 * gap)
      subTrace l (permAct l) (2 * t) (VPermTorus l k0)ᗮ ≤ ε := by
  let C : ℝ := 1200 + 2 * |a|
  have hsum_exp : Summable fun p : ℕ => (Real.exp C) ^ p / (p.factorial : ℝ) :=
    Real.summable_pow_div_factorial (Real.exp C)
  have htend_tail : Filter.Tendsto
      (fun k0 : ℕ => ∑' p : ℕ, (Real.exp C) ^ (p + k0 + 1) / ((p + k0 + 1).factorial : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := tendsto_tsum_compl_atTop_zero (f := fun p : ℕ => (Real.exp C) ^ p / (p.factorial : ℝ))
    have h2 : Filter.Tendsto (fun k0 : ℕ => ∑' p : { n : ℕ // n ∉ Finset.range (k0 + 1) },
        (Real.exp C) ^ p.1 / (p.1.factorial : ℝ)) Filter.atTop (nhds 0) :=
      h1.comp (Filter.tendsto_atTop_finset_of_monotone (fun _ _ h => Finset.range_mono (Nat.succ_le_succ h))
        (fun n => ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n)⟩))
    refine h2.congr fun k0 => ?_
    let e : ℕ ≃ { n : ℕ // n ∉ Finset.range (k0 + 1) } :=
      { toFun := fun p => ⟨p + k0 + 1, by simp⟩
        invFun := fun n => n.1 - (k0 + 1)
        left_inv := fun p => by dsimp; omega
        right_inv := fun n => by
          apply Subtype.ext; dsimp
          have h := n.2; simp at h; omega }
    exact (Equiv.tsum_eq e (fun n => (Real.exp C) ^ n.1 / (n.1.factorial : ℝ))).symm
  have hk0_ex : ∃ k0 : ℕ, ∑' p : ℕ, (Real.exp C) ^ (p + k0 + 1) / ((p + k0 + 1).factorial : ℝ) < ε / 2 := by
    have h := (Metric.tendsto_atTop.mp htend_tail) (ε / 2) (half_pos hε)
    obtain ⟨k0, hk0⟩ := h
    refine ⟨k0, ?_⟩
    have hdist := hk0 k0 le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => by positivity)] at hdist
    exact hdist
  obtain ⟨k0, hk0⟩ := hk0_ex
  refine ⟨k0, ?_⟩
  have hlog_R_lim : Filter.Tendsto (fun l : ℕ => Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop := by
    refine Real.tendsto_log_atTop.comp ?_
    refine Filter.tendsto_atTop_mono (fun l => show ((l : ℝ)) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) by
      have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
      exact_mod_cast this) tendsto_natCast_atTop_atTop
  have hrpow_log : Filter.Tendsto
      (fun l : ℕ => (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have hR : Filter.Tendsto (fun l : ℕ => (l : ℝ) + 3) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop
    have h1 : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ ((4 : ℝ) / 13)) Filter.atTop (nhds 0) :=
      tendsto_log_div_rpow_zero (by norm_num)
    have h2 : Filter.Tendsto (fun l : ℕ => (90000 : ℝ) * (Real.log ((l : ℝ) + 3) / ((l : ℝ) + 3) ^ ((4 : ℝ) / 13)))
        Filter.atTop (nhds 0) := by
      simpa using (h1.comp hR).const_mul (90000 : ℝ)
    refine h2.congr fun l => ?_
    have hpos : (0 : ℝ) < (l : ℝ) + 3 := by positivity
    have hcast : (((l + 3) ^ 3 : ℕ) : ℝ) = ((l : ℝ) + 3) ^ (3 : ℕ) := by push_cast; rfl
    rw [hcast, Real.log_pow, show -(4 : ℝ) / 13 = -((4 : ℝ) / 13) by ring, Real.rpow_neg hpos.le,
      div_eq_mul_inv]
    push_cast; ring
  have hlog_div : Filter.Tendsto
      (fun l : ℕ => Real.log (3 * Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) / Real.log (((l + 3) ^ 3 : ℕ) : ℝ))
      Filter.atTop (nhds 0) := by
    have h1 := (tendsto_log_div_rpow_zero (r := 1) (by norm_num)).comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 3) hlog_R_lim)
    have h2 : Filter.Tendsto (fun l : ℕ => 3 * (Real.log (3 * Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) /
        (3 * Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) ^ (1 : ℝ))) Filter.atTop (nhds 0) := by
      simpa using h1.const_mul 3
    refine h2.congr' ?_
    filter_upwards [hlog_R_lim.eventually_gt_atTop 1] with l hl
    rw [Real.rpow_one]; field_simp
  have hN_exp_zero : Filter.Tendsto
      (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ) *
        Real.exp (-((((l + 3) ^ 3 : ℕ) : ℝ) / Real.log (((l + 3) ^ 3 : ℕ) : ℝ))))
      Filter.atTop (nhds 0) := by
    have hN_lim : Filter.Tendsto (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun l => show ((l : ℝ)) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) by
        have : l ≤ (l + 3) ^ 3 := le_trans (by omega) (Nat.le_self_pow (by norm_num) (l + 3))
        exact_mod_cast this) tendsto_natCast_atTop_atTop
    have hsqrt_le : ∀ᶠ l : ℕ in Filter.atTop,
        Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ) / Real.log (((l + 3) ^ 3 : ℕ) : ℝ) := by
      have hsq := (tendsto_log_div_rpow_zero (r := (1 : ℝ) / 2) (by norm_num)).comp hN_lim
      filter_upwards [hN_lim.eventually_gt_atTop 4, hsq.eventually (gt_mem_nhds one_pos)] with l hl hle
      have hl_pos : 0 < (((l + 3) ^ 3 : ℕ) : ℝ) := by linarith
      have hlog_pos : 0 < Real.log (((l + 3) ^ 3 : ℕ) : ℝ) := Real.log_pos (by linarith)
      dsimp only [Function.comp_apply] at hle
      rw [← Real.sqrt_eq_rpow] at hle
      have h1 : Real.log (((l + 3) ^ 3 : ℕ) : ℝ) ≤ Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) := by
        rw [div_lt_one (Real.sqrt_pos.mpr hl_pos)] at hle; exact hle.le
      rw [le_div_iff₀ hlog_pos]
      calc Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ)
          ≤ Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) * Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
        _ = (((l + 3) ^ 3 : ℕ) : ℝ) := Real.mul_self_sqrt hl_pos.le
    have hexp_sq : Filter.Tendsto
        (fun l : ℕ => (((l + 3) ^ 3 : ℕ) : ℝ) * Real.exp (-Real.sqrt (((l + 3) ^ 3 : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
        (Filter.tendsto_atTop_mono (fun l => le_rfl) (Real.tendsto_sqrt_atTop.comp hN_lim))
      refine h1.congr' ?_
      filter_upwards [hN_lim.eventually_gt_atTop 1] with l hl
      simp only [Function.comp_apply, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (((l + 3) ^ 3 : ℕ) : ℝ))]
    refine squeeze_zero' (Filter.Eventually.of_forall fun l => by positivity) ?_ hexp_sq
    filter_upwards [hsqrt_le] with l hl
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hl)) (Nat.cast_nonneg _)
  have hev_log : ∀ᶠ l : ℕ in Filter.atTop, 10000 + 4 * |a| < Real.log (((l + 3) ^ 3 : ℕ) : ℝ) :=
    hlog_R_lim.eventually_gt_atTop _
  have hev_eps : ∀ᶠ l : ℕ in Filter.atTop,
      (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) * Real.log (((l + 3) ^ 3 : ℕ) : ℝ) < 1 :=
    hrpow_log.eventually (gt_mem_nhds one_pos)
  have hev_eps2 : ∀ᶠ l : ℕ in Filter.atTop,
      (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) < 1 / 10 := by
    filter_upwards [hev_log, hev_eps] with l hl he
    have hpos : (10 : ℝ) < Real.log (((l + 3) ^ 3 : ℕ) : ℝ) := by linarith [abs_nonneg a]
    nlinarith [show (0 : ℝ) ≤ (30000 : ℝ) * ((l : ℝ) + 3) ^ (-(4 : ℝ) / 13) by positivity]
  have hev_ld : ∀ᶠ l : ℕ in Filter.atTop,
      Real.log (3 * Real.log (((l + 3) ^ 3 : ℕ) : ℝ)) / Real.log (((l + 3) ^ 3 : ℕ) : ℝ) < 1 / 10 :=
    hlog_div.eventually (gt_mem_nhds (by norm_num))
  have hev_tail2 : ∀ᶠ l : ℕ in Filter.atTop,
      (((l + 3) ^ 3 : ℕ) : ℝ) *
        Real.exp (-((((l + 3) ^ 3 : ℕ) : ℝ) / Real.log (((l + 3) ^ 3 : ℕ) : ℝ))) < ε / 2 :=
    hN_exp_zero.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hev_log, hev_eps, hev_eps2, hev_ld, hev_tail2] with l hlg heps heps2 hld htail2
  intro R N gap t
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith [abs_nonneg a]
  have hgap_pos : 0 < gap := by
    dsimp only [gap]
    have h1 : 0 < 2 * Real.pi / R := div_pos Real.two_pi_pos hR_pos
    have h2 : 2 * Real.pi / R ≤ Real.pi := by
      rw [div_le_iff₀ hR_pos]
      have hR3 : (3 : ℝ) ≤ R := by dsimp [R]; linarith
      nlinarith [Real.pi_pos]
    have hcos : Real.cos (2 * Real.pi / R) < Real.cos 0 :=
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h1.le, h2⟩ h1
    rw [Real.cos_zero] at hcos
    linarith
  have hgap_le : gap ≤ 2 * Real.pi ^ 2 / R ^ 2 := by
    dsimp only [gap]
    have h1 := one_sub_cos_le_half_sq (2 * Real.pi / R)
    calc 1 - Real.cos (2 * Real.pi / R)
        ≤ (2 * Real.pi / R) ^ 2 / 2 := h1
      _ = 2 * Real.pi ^ 2 / R ^ 2 := by field_simp
  have h2R2_gap : 2 * R ^ 2 * gap ≤ 40 := by
    have h1 : 2 * R ^ 2 * gap ≤ 2 * R ^ 2 * (2 * Real.pi ^ 2 / R ^ 2) :=
      mul_le_mul_of_nonneg_left hgap_le (by positivity)
    have h2 : 2 * R ^ 2 * (2 * Real.pi ^ 2 / R ^ 2) = 4 * Real.pi ^ 2 := by field_simp; ring
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h2t_gap : 2 * t * gap = Real.log (N : ℝ) + 2 * a := by
    dsimp only [t]; field_simp
  have ht_ge : 2 * R ^ 2 ≤ 2 * t := by
    have h1 : 2 * R ^ 2 * gap ≤ 2 * t * gap := by
      rw [h2t_gap]; linarith [neg_abs_le a]
    exact le_of_mul_le_mul_right h1 hgap_pos
  have hmain := large_p_tail_bound l k0 ht_ge
  dsimp only at hmain
  refine hmain.trans ?_
  let c_l : ℝ := (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * gap
  let M_cut : ℕ := Nat.floor ((N : ℝ) / Real.log (N : ℝ))
  let S_small := (Finset.Icc (k0 + 1) N).filter fun p => p ≤ M_cut
  let S_big := (Finset.Icc (k0 + 1) N).filter fun p => M_cut < p
  have hsplit_p : ∑ p ∈ Finset.Icc (k0 + 1) N,
      (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
        (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) =
      ∑ p ∈ S_small, (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
        (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) +
      ∑ p ∈ S_big, (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
        (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) :=
    (Finset.sum_filter_add_sum_filter_not (Finset.Icc (k0 + 1) N) (fun p => p ≤ M_cut) _).symm.trans (by
      congr 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext p; simp [S_big, not_le])
  rw [hsplit_p]
  have h_fac_ge : Real.log (N : ℝ) - 2 * |a| - 45 ≤ (2 * t - 2 * R ^ 2) * c_l := by
    have hA : Real.log (N : ℝ) - 2 * |a| - 40 ≤ (2 * t - 2 * R ^ 2) * gap := by
      have h1 : (2 * t - 2 * R ^ 2) * gap = 2 * t * gap - 2 * R ^ 2 * gap := by ring
      rw [h1, h2t_gap]
      linarith [neg_abs_le a]
    have hcl_eq : (2 * t - 2 * R ^ 2) * c_l =
        (1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13)) * ((2 * t - 2 * R ^ 2) * gap) := by
      dsimp only [c_l]; ring
    rw [hcl_eq]
    have h1m_nn : 0 ≤ 1 - (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hA h1m_nn
    have herr : (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) * Real.log (N : ℝ) < 1 := heps
    have hnn_eps : 0 ≤ (30000 : ℝ) * R ^ (-(4 : ℝ) / 13) := by positivity
    nlinarith [abs_nonneg a]
  have hsmall_le : ∑ p ∈ S_small, (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
      (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) ≤ ε / 2 := by
    have hterm : ∀ p ∈ S_small,
        (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) ≤
        (Real.exp C) ^ p / (p.factorial : ℝ) := by
      intro p hp
      have hp_le_M : p ≤ M_cut := (Finset.mem_filter.mp hp).2
      have hp_Nlog : (p : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) :=
        (Nat.cast_le.mpr hp_le_M).trans (Nat.floor_le (by positivity))
      have hp_div : (p : ℝ) / (N : ℝ) * Real.log (N : ℝ) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_one hN_pos]
        exact (le_div_iff₀ hlogN_pos).mp hp_Nlog
      have hp_div_le1 : (p : ℝ) / (N : ℝ) ≤ 1 := by
        have h1 : (p : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2
        exact (div_le_one hN_pos).mpr h1
      have hch : (N.choose p : ℝ) ≤ (N : ℝ) ^ p / (p.factorial : ℝ) := by
        have hnat : N.choose p * p.factorial ≤ N ^ p := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow N p
        have hpf : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
        exact (le_div_iff₀ hpf).mpr (by exact_mod_cast hnat)
      have hNp_exp : (N : ℝ) ^ p = Real.exp ((p : ℝ) * Real.log (N : ℝ)) := by
        rw [Real.exp_nat_mul, Real.exp_log hN_pos]
      have hmax_ge : (p : ℝ) * (1 - (p : ℝ) / (N : ℝ)) ≤
          max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) := le_max_right _ _
      have hcl_nn : 0 ≤ (2 * t - 2 * R ^ 2) * c_l := by linarith [abs_nonneg a]
      have hexp_le : (p : ℝ) * Real.log (N : ℝ) + (1100 * (p : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) ≤
          C * (p : ℝ) := by
        have h1 : (2 * t - 2 * R ^ 2) * c_l * ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) ≤
            (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hmax_ge hcl_nn
        have h2 : (Real.log (N : ℝ) - 2 * |a| - 45) * ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) ≤
            (2 * t - 2 * R ^ 2) * c_l * ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) :=
          mul_le_mul_of_nonneg_right h_fac_ge (mul_nonneg (Nat.cast_nonneg _) (by linarith))
        have h3 : (Real.log (N : ℝ) - 2 * |a| - 45) * ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) =
            (p : ℝ) * Real.log (N : ℝ) - (p : ℝ) * ((p : ℝ) / (N : ℝ) * Real.log (N : ℝ)) -
            (2 * |a| + 45) * (p : ℝ) * (1 - (p : ℝ) / (N : ℝ)) := by ring
        have h4 : (2 * |a| + 45) * (p : ℝ) * (1 - (p : ℝ) / (N : ℝ)) ≤ (2 * |a| + 45) * (p : ℝ) := by
          have hnn : 0 ≤ (2 * |a| + 45) * (p : ℝ) := mul_nonneg (by linarith [abs_nonneg a]) (Nat.cast_nonneg _)
          have h1m : 1 - (p : ℝ) / (N : ℝ) ≤ 1 := by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) p) hN_pos.le]
          calc (2 * |a| + 45) * (p : ℝ) * (1 - (p : ℝ) / (N : ℝ))
              ≤ (2 * |a| + 45) * (p : ℝ) * 1 := mul_le_mul_of_nonneg_left h1m hnn
            _ = (2 * |a| + 45) * (p : ℝ) := mul_one _
        have h5 : (p : ℝ) * ((p : ℝ) / (N : ℝ) * Real.log (N : ℝ)) ≤ (p : ℝ) := by
          calc (p : ℝ) * ((p : ℝ) / (N : ℝ) * Real.log (N : ℝ))
              ≤ (p : ℝ) * 1 := mul_le_mul_of_nonneg_left hp_div (Nat.cast_nonneg _)
            _ = (p : ℝ) := mul_one _
        dsimp only [C]
        linarith [Nat.cast_nonneg (α := ℝ) p]
      calc (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
            (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))
          ≤ ((N : ℝ) ^ p / (p.factorial : ℝ)) * Real.exp (1100 * (p : ℝ) -
              (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) :=
            mul_le_mul_of_nonneg_right hch (Real.exp_pos _).le
        _ = Real.exp ((p : ℝ) * Real.log (N : ℝ) + (1100 * (p : ℝ) -
              (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))) /
              (p.factorial : ℝ) := by
            rw [hNp_exp, div_mul_eq_mul_div, ← Real.exp_add]
        _ ≤ Real.exp (C * (p : ℝ)) / (p.factorial : ℝ) :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr hexp_le) (Nat.cast_nonneg _)
        _ = (Real.exp C) ^ p / (p.factorial : ℝ) := by
            rw [← Real.exp_nat_mul, mul_comm (p : ℝ) C]
    have hsum1 := (Finset.sum_le_sum hterm).trans (by
      have hsub : S_small ⊆ Finset.Icc (k0 + 1) N := Finset.filter_subset _ _
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
    have hsum2 : ∑ p ∈ Finset.Icc (k0 + 1) N, (Real.exp C) ^ p / (p.factorial : ℝ) ≤
        ∑' p : ℕ, (Real.exp C) ^ (p + k0 + 1) / ((p + k0 + 1).factorial : ℝ) := by
      have hsh : ∑ p ∈ Finset.Icc (k0 + 1) N, (Real.exp C) ^ p / (p.factorial : ℝ) =
          ∑ m ∈ Finset.range (N - k0), (Real.exp C) ^ (m + k0 + 1) / ((m + k0 + 1).factorial : ℝ) := by
        refine Finset.sum_bij (fun p _ => p - (k0 + 1)) ?_ ?_ ?_ ?_
        · intro p hp; have := Finset.mem_Icc.mp hp; exact Finset.mem_range.mpr (by omega)
        · intro p₁ h1 p₂ h2 heq
          have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega
        · intro m hm
          have := Finset.mem_range.mp hm
          exact ⟨m + k0 + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro p hp
          have := Finset.mem_Icc.mp hp
          have heq : p - (k0 + 1) + k0 + 1 = p := by omega
          rw [heq]
      rw [hsh]
      have hsumm : Summable fun m : ℕ => (Real.exp C) ^ (m + k0 + 1) / ((m + k0 + 1).factorial : ℝ) := by
        have := hsum_exp.comp_injective (show Function.Injective (fun m : ℕ => m + k0 + 1) by intro a b h; dsimp only at h; omega)
        exact this
      exact hsumm.sum_le_tsum (Finset.range (N - k0)) fun _ _ => by positivity
    exact (hsum1.trans hsum2).trans hk0.le
  have hbig_le : ∑ p ∈ S_big, (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
      (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) ≤ ε / 2 := by
    have hterm : ∀ p ∈ S_big,
        (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
          (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)))) ≤
        Real.exp (-((N : ℝ) / Real.log (N : ℝ))) := by
      intro p hp
      have hp_gt : M_cut < p := (Finset.mem_filter.mp hp).2
      have hp_gtR : (N : ℝ) / Real.log (N : ℝ) < (p : ℝ) := by
        have h1 : (M_cut : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_gt
        have h2 : (N : ℝ) / Real.log (N : ℝ) < (M_cut : ℝ) + 1 := Nat.lt_floor_add_one _
        linarith
      have hp_pos : (0 : ℝ) < (p : ℝ) := lt_trans (by positivity) hp_gtR
      have hch_exp : (N.choose p : ℝ) ≤ Real.exp ((p : ℝ) * Real.log (3 * Real.log (N : ℝ))) := by
        have hnat : N.choose p * p.factorial ≤ N ^ p := by
          rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
          exact Nat.descFactorial_le_pow N p
        have hpf_pos : (0 : ℝ) < (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
        have hch : (N.choose p : ℝ) ≤ (N : ℝ) ^ p / (p.factorial : ℝ) :=
          (le_div_iff₀ hpf_pos).mpr (by exact_mod_cast hnat)
        have hp_fac : (p : ℝ) ^ p / (p.factorial : ℝ) ≤ Real.exp (p : ℝ) := by
          have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg (α := ℝ) p) (p + 1)
          have h2 : (p : ℝ) ^ p / (p.factorial : ℝ) ≤
              ∑ i ∈ Finset.range (p + 1), (p : ℝ) ^ i / (i.factorial : ℝ) :=
            Finset.single_le_sum (f := fun i => (p : ℝ) ^ i / (i.factorial : ℝ))
              (fun i _ => div_nonneg (pow_nonneg (Nat.cast_nonneg _) i) (Nat.cast_nonneg _))
              (Finset.mem_range.mpr (Nat.lt_succ_self p))
          exact h2.trans h1
        have hNp : (N : ℝ) / (p : ℝ) ≤ Real.log (N : ℝ) := by
          rw [div_le_iff₀ hp_pos]
          have := (div_lt_iff₀ hlogN_pos).mp hp_gtR
          linarith
        have h3_ge : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        have h1 : (N : ℝ) ^ p / (p.factorial : ℝ) = ((N : ℝ) / (p : ℝ)) ^ p * ((p : ℝ) ^ p / (p.factorial : ℝ)) := by
          rw [div_pow]; field_simp
        have h2 : (N.choose p : ℝ) ≤ (3 * Real.log (N : ℝ)) ^ p := by
          calc (N.choose p : ℝ)
              ≤ (N : ℝ) ^ p / (p.factorial : ℝ) := hch
            _ = ((N : ℝ) / (p : ℝ)) ^ p * ((p : ℝ) ^ p / (p.factorial : ℝ)) := h1
            _ ≤ (Real.log (N : ℝ)) ^ p * Real.exp (p : ℝ) :=
                mul_le_mul (pow_le_pow_left₀ (by positivity) hNp p) hp_fac (by positivity) (by positivity)
            _ ≤ (Real.log (N : ℝ)) ^ p * (3 : ℝ) ^ p := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [show Real.exp (p : ℝ) = Real.exp 1 ^ p by rw [← Real.exp_nat_mul, mul_one]]
                exact pow_le_pow_left₀ (Real.exp_pos _).le h3_ge p
            _ = (3 * Real.log (N : ℝ)) ^ p := by rw [mul_pow]; ring
        have h3pos : 0 < 3 * Real.log (N : ℝ) := by positivity
        rwa [← Real.exp_log h3pos, ← Real.exp_nat_mul] at h2
      have hmax_ge : (p : ℝ) / 2 ≤ max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))) := le_max_left _ _
      have hcl_nn : 0 ≤ (2 * t - 2 * R ^ 2) * c_l := by linarith [abs_nonneg a]
      have hlog3 : Real.log (3 * Real.log (N : ℝ)) ≤ (1 / 10) * Real.log (N : ℝ) := by
        have := (div_lt_iff₀ hlogN_pos).mp hld; linarith
      calc (N.choose p : ℝ) * Real.exp (1100 * (p : ℝ) -
            (2 * t - 2 * R ^ 2) * c_l * max ((p : ℝ) / 2) ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ))))
          ≤ Real.exp ((p : ℝ) * Real.log (3 * Real.log (N : ℝ))) * Real.exp (1100 * (p : ℝ) -
              (2 * t - 2 * R ^ 2) * c_l * ((p : ℝ) / 2)) := by
            refine mul_le_mul hch_exp (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
            have := mul_le_mul_of_nonneg_left hmax_ge hcl_nn; linarith
        _ = Real.exp ((p : ℝ) * (Real.log (3 * Real.log (N : ℝ)) + 1100 - (2 * t - 2 * R ^ 2) * c_l / 2)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-(p : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have hcoef : Real.log (3 * Real.log (N : ℝ)) + 1100 - (2 * t - 2 * R ^ 2) * c_l / 2 ≤ -1 := by
              linarith [hlog3, h_fac_ge, hlg, abs_nonneg a]
            calc (p : ℝ) * (Real.log (3 * Real.log (N : ℝ)) + 1100 - (2 * t - 2 * R ^ 2) * c_l / 2)
                ≤ (p : ℝ) * (-1) := mul_le_mul_of_nonneg_left hcoef hp_pos.le
              _ = -(p : ℝ) := by ring
        _ ≤ Real.exp (-((N : ℝ) / Real.log (N : ℝ))) := Real.exp_le_exp.mpr (by linarith)
    have hsum1 := Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum1
    have hcard_le : (S_big.card : ℝ) ≤ (N : ℝ) := by
      have h1 : S_big.card ≤ (Finset.Icc (k0 + 1) N).card := Finset.card_le_card (Finset.filter_subset _ _)
      have h2 : (Finset.Icc (k0 + 1) N).card ≤ N := by rw [Nat.card_Icc]; omega
      exact_mod_cast h1.trans h2
    have hsum2 : (S_big.card : ℝ) * Real.exp (-((N : ℝ) / Real.log (N : ℝ))) ≤
        (N : ℝ) * Real.exp (-((N : ℝ) / Real.log (N : ℝ))) :=
      mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
    exact (hsum1.trans hsum2).trans htail2.le
  linarith

end PartitionCountAndTail

end FerroPermCmp
