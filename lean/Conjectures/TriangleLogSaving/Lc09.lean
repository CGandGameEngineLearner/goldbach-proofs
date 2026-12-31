import Mathlib
open Finset
open scoped symmDiff
set_option maxHeartbeats 1500000 in
private theorem lcpar {r : ℕ} (A B D : Finset (Fin r)) :
    ((A ∆ B) ∩ D).card % 2 = ((A ∩ D).card + (B ∩ D).card) % 2 := by
  have eq : (A ∆ B) ∩ D = ((A ∩ D) ∪ (B ∩ D)) \ ((A ∩ D) ∩ (B ∩ D)) := by
    ext x
    simp only [mem_inter, mem_symmDiff, mem_sdiff, mem_union]
    tauto
  rw [eq, card_sdiff_of_subset (inter_subset_left.trans subset_union_left)]
  have h := card_union_add_card_inter (A ∩ D) (B ∩ D)
  have le := card_le_card (show (A ∩ D) ∩ (B ∩ D) ⊆ (A ∩ D) ∪ (B ∩ D) from
    inter_subset_left.trans subset_union_left)
  omega

set_option maxHeartbeats 1500000 in
private theorem lcZsum {α : Type} (S : Finset α) (g : α → ℝ)
    (h : ∀ x ∈ S, ∃ z : ℤ, g x = z) : ∃ z : ℤ, ∑ x ∈ S, g x = z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨z, hz⟩ := h x (mem_insert_self _ _)
    obtain ⟨t, ht⟩ := ih fun y hy => h y (mem_insert_of_mem hy)
    exact ⟨z+t, by rw [sum_insert hx, hz, ht, Int.cast_add]⟩

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.Lc09 : (open scoped Classical in
∀ r : ℕ, 2 ≤ r →
let achievable := fun (m d b : ℕ) =>
  ∃ (L : Fin m → Finset (Fin r)) (c : Fin m → Bool) (a : Finset (Fin m) → ℝ),
    let f := fun T : Finset (Fin m) => ∑ I ∈ T.powerset, a I
    let code := fun w : Finset (Fin r) =>
      Finset.univ.filter fun i => (Odd (w ∩ L i).card) ↔ (c i = false)
    (∀ I, a I ≠ 0 → I.card ≤ d) ∧
    (∀ w, f (code w) = if w = Finset.univ then 1 else 0) ∧
    (Finset.univ.filter fun T => ¬∃ z : ℤ, f T = z).card = b
(∀ m d b : ℕ, d < r → achievable m d b → 2^m ≤ b*2^d) ∧
  achievable (r+1) (r-1) 4) := by
  classical
  intro r hr achievable
  have lower : ∀ m d b : ℕ, d < r → achievable m d b → 2^m ≤ b*2^d := by
    intro m d b hd h
    obtain ⟨L,c,a,h⟩ := h
    let f := fun T : Finset (Fin m) => ∑ I ∈ T.powerset, a I
    let C := fun w : Finset (Fin r) =>
      univ.filter fun i => (Odd (w ∩ L i).card) ↔ (c i = false)
    obtain ⟨hdeg,heval,hb⟩ := h
    change ∀ w, f (C w) = _ at heval
    have hn : ∃ I, ¬ ∃ z : ℤ, a I = z := by
      by_contra! h
      choose g hg using h
      have hh (w : Finset (Fin r)) :
          ∑ I ∈ (C w).powerset, g I = if w = univ then 1 else 0 := by
        have he := heval w
        simp only [f, hg] at he
        exact_mod_cast he
      have hh' (w : Finset (Fin r)) :
          (∑ I, if I ⊆ C w then (g I : ZMod 2) else 0) = if w = univ then 1 else 0 := by
        rw [← sum_filter, show univ.filter (fun I => I ⊆ C w) = (C w).powerset by ext; simp]
        simpa using congrArg (fun z : ℤ => (z : ZMod 2)) (hh w)
      have hs : (∑ w, ∑ I, if I ⊆ C w then (g I : ZMod 2) else 0) = 1 := by simp [hh']
      rw [sum_comm] at hs
      apply one_ne_zero (α := ZMod 2)
      rw [← hs]
      apply sum_eq_zero
      intro I _
      by_cases hz : a I = 0
      · have gz : g I = 0 := by exact_mod_cast (hg I).symm.trans hz
        simp [gz]
      have hlt : I.card < r := lt_of_le_of_lt (hdeg I hz) hd
      let R := fun w : Finset (Fin r) => fun i : ↥I => decide (Odd (w ∩ L i).card)
      obtain ⟨A,B,hne,hAB⟩ := Fintype.exists_ne_map_eq_of_card_lt R (by
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Fintype.card_finset,
          Fintype.card_fin]
        exact pow_lt_pow_right₀ (by decide) hlt)
      let U := A ∆ B
      have hinv (w : Finset (Fin r)) : I ⊆ C (w ∆ U) ↔ I ⊆ C w := by
        have hi (i : Fin m) (hi : i ∈ I) : i ∈ C (w ∆ U) ↔ i ∈ C w := by
          have hh0 := congrFun hAB ⟨i,hi⟩
          simp only [R, decide_eq_decide, Nat.odd_iff] at hh0
          have h1 := lcpar A B (L i)
          have h2 := lcpar w U (L i)
          have eq : ((w ∆ U) ∩ L i).card % 2 = (w ∩ L i).card % 2 := by
            change (A ∩ L i).card % 2 = 1 ↔ (B ∩ L i).card % 2 = 1 at hh0
            unfold U at *
            omega
          simp only [C, mem_filter, Nat.odd_iff, eq]
        exact ⟨fun h i hi' => (hi i hi').mp (h hi'), fun h i hi' => (hi i hi').mpr (h hi')⟩
      apply sum_involution (fun w _ => w ∆ U)
      · intro w _
        simp only [hinv]
        generalize (if I ⊆ C w then (g I : ZMod 2) else 0) = q
        rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
      · intro w _ _ eq
        apply hne
        ext i
        have hi := Finset.ext_iff.mp eq i
        simp only [U, mem_symmDiff] at hi
        tauto
      · exact fun _ _ => mem_univ _
      · exact fun _ _ => symmDiff_symmDiff_cancel_right _ _
    let Bad := univ.filter fun I => ¬ ∃ z : ℤ, a I = z
    obtain ⟨I,hI,hmax⟩ := exists_max_image Bad card (by simpa [Bad, Finset.Nonempty] using hn)
    have hIn := (mem_filter.mp hI).2
    have hId := hdeg I (fun he => hIn ⟨0, by simp [he]⟩)
    let D := univ.filter fun T => ¬ ∃ z : ℤ, f T = z
    change D.card = b at hb
    have hcard : (Iᶜ.powerset).card ≤ D.card := by
      apply card_le_card_of_surjOn (fun X => X \ I)
      intro T hT
      have hTI := mem_powerset.mp hT
      by_contra hmiss
      have hg (A : Finset (Fin m)) (hA : A ⊆ I) : ∃ z : ℤ, f (A ∪ T) = z := by
        by_contra hn'
        apply hmiss
        refine ⟨A ∪ T, mem_filter.mpr ⟨mem_univ _, hn'⟩, ?_⟩
        ext x
        simp only [mem_sdiff, mem_union]
        have h1 : x ∈ T → x ∉ I := fun h => mem_compl.mp (hTI h)
        have h2 : x ∈ A → x ∈ I := fun h => hA h
        tauto
      let S := (I ∪ T).powerset
      let R := fun X => X ∩ I
      let V := fun A => S.filter fun X => R X = A
      let G := fun A => ∑ X ∈ V A, a X
      have heq (A : Finset (Fin m)) (hA : A ⊆ I) : ∑ J ∈ A.powerset, G J = f (A ∪ T) := by
        let U := (A ∪ T).powerset
        have hh : ∑ J ∈ A.powerset, G J = ∑ J, ∑ X ∈ U with R X = J, a X := by
          rw [← sum_subset (subset_univ A.powerset) (f := fun J => ∑ X ∈ U with R X = J, a X)]
          · apply sum_congr rfl
            intro J hJ
            have hJA := mem_powerset.mp hJ
            have hv : V J = U.filter (fun X => R X = J) := by
              ext X
              simp only [V, S, U, mem_filter, mem_powerset]
              constructor
              · rintro ⟨hx,rfl⟩
                refine ⟨?_,rfl⟩
                intro x hx'
                rcases mem_union.mp (hx hx') with hi | ht
                · exact mem_union_left _ (hJA (mem_inter.mpr ⟨hx',hi⟩))
                · exact mem_union_right _ ht
              · exact fun hh => ⟨hh.1.trans (union_subset_union_left hA), hh.2⟩
            exact congrArg (fun Y => ∑ X ∈ Y, a X) hv
          · intro J _ hJ
            apply sum_eq_zero
            intro X hX
            obtain ⟨hXU,rfl⟩ := mem_filter.mp hX
            exfalso
            apply hJ
            apply mem_powerset.mpr
            intro x hx
            obtain ⟨hx,hi⟩ := mem_inter.mp hx
            exact (mem_union.mp ((mem_powerset.mp hXU) hx)).resolve_right
              (fun ht => mem_compl.mp (hTI ht) hi)
        exact hh.trans (sum_fiberwise U R a)
      have hG (A : Finset (Fin m)) (hA : A ⊆ I) : ∃ z : ℤ, G A = z := by
        induction A using Finset.strongInductionOn
        · rename_i A ih
          obtain ⟨z, hz⟩ := hg A hA
          rw [← heq A hA, ← add_sum_erase A.powerset G (mem_powerset.mpr (Subset.refl A))] at hz
          obtain ⟨k,hk⟩ := lcZsum (A.powerset.erase A) G (by
            intro J hJ
            obtain ⟨hne,hj⟩ := mem_erase.mp hJ
            have hja := mem_powerset.mp hj
            exact ih J (Finset.ssubset_iff_subset_ne.mpr ⟨hja,hne⟩) (hja.trans hA))
          exact ⟨z-k, by rw [Int.cast_sub, ← hz, ← hk, add_sub_cancel_right]⟩
      have hi : I ∈ V I := mem_filter.mpr ⟨mem_powerset.mpr subset_union_left, inter_self _⟩
      obtain ⟨z,hz⟩ := hG I (Subset.refl I)
      unfold G at hz
      rw [← add_sum_erase _ _ hi] at hz
      obtain ⟨k,hk⟩ := lcZsum ((V I).erase I) a (by
        intro X hX
        obtain ⟨hne,hx⟩ := mem_erase.mp hX
        have hXI : X ∩ I = I := (mem_filter.mp hx).2
        have hsub : I ⊆ X := by
                                  rw [← hXI]
                                  exact inter_subset_left
        by_contra hbad
        exact (not_lt.mpr (hmax X (mem_filter.mpr ⟨mem_univ _, hbad⟩)))
          (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)))
      exact hIn ⟨z-k, by rw [Int.cast_sub, ← hz, ← hk, add_sub_cancel_right]⟩
    rw [card_powerset, card_compl, Fintype.card_fin, hb] at hcard
    calc
      2 ^ m ≤ 2 ^ (m - I.card + d) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ b * 2 ^ d := by rw [pow_add]; exact Nat.mul_le_mul_right _ hcard


  refine ⟨lower, ?_⟩
  let u : Fin r := ⟨0,by omega⟩
  let v : Fin r := ⟨1,by omega⟩
  let x := u.castSucc
  let y := v.castSucc
  let z := Fin.last r
  have huv : u ≠ v := by simp [u,v]
  have hxy : x ≠ y := by simp [x,y,huv]
  have hxz : x ≠ z := Fin.castSucc_ne_last u
  have hyz : y ≠ z := Fin.castSucc_ne_last v
  let B := ({x,y,z} : Finset (Fin (r+1)))ᶜ
  have hB : B.card = r - 2 := by
    simp [B, card_compl, hxy,hxz,hyz]
    omega
  let L : Fin (r+1) → Finset (Fin r) := Fin.lastCases {u,v} (fun i => {i})
  let a := fun I : Finset (Fin (r+1)) =>
    (if I = insert x B then (1:ℝ)/2 else 0) + (if I = insert y B then (1:ℝ)/2 else 0) -
    (if I = insert z B then (1:ℝ)/2 else 0)
  let f := fun T : Finset (Fin (r+1)) => ∑ I ∈ T.powerset, a I
  let C := fun w : Finset (Fin r) =>
    univ.filter fun i => (Odd (w ∩ L i).card) ↔ (false = false)
  have formula (T : Finset (Fin (r+1))) : f T =
      (if x ∈ T ∧ B ⊆ T then (1:ℝ)/2 else 0) + (if y ∈ T ∧ B ⊆ T then (1:ℝ)/2 else 0) -
      (if z ∈ T ∧ B ⊆ T then (1:ℝ)/2 else 0) := by
    simp only [f,a,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_powerset,insert_subset_iff]
  let Bad := univ.filter fun T => ¬ ∃ k : ℤ, f T = k
  have hac : achievable (r+1) (r-1) Bad.card := by
    refine ⟨L,fun _ => false,a,?_,?_,rfl⟩
    · intro I hi
      have hcard (i) : (insert i B).card ≤ r - 1 := by
        have h := card_insert_le i B
        omega
      by_contra h
      have hn (i) : I ≠ insert i B := by rintro rfl; exact h (hcard i)
      simp [a,hn] at hi
    · intro w
      change f (C w) = _
      have hc (i : Fin r) : i.castSucc ∈ C w ↔ i ∈ w := by
        by_cases hi : i ∈ w <;> simp [C,L,hi, Nat.odd_iff]
      have hlast : z ∈ C w ↔ ¬ (u ∈ w ↔ v ∈ w) := by
        have eq : w ∩ {u,v} = (if u ∈ w then {u} else ∅) ∪ (if v ∈ w then {v} else ∅) := by
          ext i
          by_cases hu : u ∈ w <;> by_cases hv : v ∈ w <;> simp [hu,hv] <;> grind
        simp only [C,mem_filter,mem_univ,L,z,Fin.lastCases_last,eq]
        by_cases hu : u ∈ w <;> by_cases hv : v ∈ w <;> simp [hu,hv,huv,Nat.odd_iff]
      have hw : w = univ ↔ (u ∈ w ∧ v ∈ w ∧ B ⊆ C w) := by
        constructor
        · rintro rfl
          refine ⟨mem_univ _,mem_univ _,?_⟩
          intro i
          refine Fin.lastCases ?_ ?_ i
          · simp [B,z]
          · intro j _
            exact (hc j).mpr (mem_univ _)
        · rintro ⟨hu,hv,hb⟩
          apply eq_univ_of_forall
          intro i
          by_cases hi : i = u
          · exact hi.symm ▸ hu
          by_cases hj : i = v
          · exact hj.symm ▸ hv
          exact (hc i).mp (hb (by simp [B,x,y,z,hi,hj]))
      rw [formula]
      have hcx : x ∈ C w ↔ u ∈ w := hc u
      have hcy : y ∈ C w ↔ v ∈ w := hc v
      simp only [hcx,hcy,hlast,hw]
      by_cases hu : u ∈ w <;> by_cases hv : v ∈ w <;> by_cases hb : B ⊆ C w <;>
        norm_num [hu,hv,hb]
  have hbad (T : Finset (Fin (r+1))) (hT : T ∈ Bad) :
      B ⊆ T ∧ (z ∈ T ↔ (x ∈ T ↔ y ∈ T)) := by
    have hn := (mem_filter.mp hT).2
    rw [formula] at hn
    by_cases hb : B ⊆ T
    · refine ⟨hb, ?_⟩
      by_cases hx : x ∈ T <;> by_cases hy : y ∈ T <;> by_cases hz : z ∈ T <;>
        simp only [hb,hx,hy,hz] at hn ⊢ <;> first
          | tauto
          | (exfalso; apply hn; refine ⟨0, ?_⟩; norm_num; done)
          | (exfalso; apply hn; refine ⟨1, ?_⟩; norm_num; done)
    · exact False.elim (hn ⟨0,by simp [hb]⟩)
  have hle : Bad.card ≤ 4 := by
    let R := fun T : Finset (Fin (r+1)) => (decide (x ∈ T),decide (y ∈ T))
    have h : Bad.card ≤ (univ : Finset (Bool × Bool)).card := by
      apply card_le_card_of_injOn R (fun _ _ => mem_univ _)
      intro S hS T hT he
      simp only [R,Prod.mk.injEq,decide_eq_decide] at he
      obtain ⟨hs,hsz⟩ := hbad S hS
      obtain ⟨ht,htz⟩ := hbad T hT
      ext i
      by_cases hi : i = x
      · rw [hi]; exact he.1
      by_cases hj : i = y
      · rw [hj]; exact he.2
      by_cases hk : i = z
      · rw [hk,hsz,htz,he.1,he.2]
      have hiB : i ∈ B := by simp [B,hi,hj,hk]
      exact iff_of_true (hs hiB) (ht hiB)
    simpa using h
  have hge := lower _ _ _ (by omega) hac
  have hpow : (2:ℕ) ^ (r+1) = 4 * 2^(r-1) := by rw [show r+1 = 2 + (r-1) by omega,pow_add]; rfl
  rw [hpow] at hge
  have he : Bad.card = 4 := le_antisymm hle (Nat.le_of_mul_le_mul_right hge (by positivity))
  rwa [he] at hac


