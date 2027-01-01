import Mathlib

open Finset

set_option maxHeartbeats 2500000 in

theorem Conjectures.SampleCompression.VcOneUnboundedLocalRank : (by
  classical
  exact ∀ N : ℕ, ∃ n : ℕ, 12 ≤ n ∧
    let X := Fin n
    let H : Set (X → Bool) := {h | (Finset.univ.filter fun x => h x = true).card ≤ 1}
    let sh := fun U : Finset X =>
      ∀ b : X → Bool, ∃ h ∈ H, ∀ x ∈ U, h x = b x
    let T := {U : Finset X // U.card = 3}
    let I := T × (X → Bool)
    let hit := fun (S : Finset X) (i : I) =>
      i.1.val ⊆ S ∧ ∀ x ∈ S, i.2 x = false
    ((∀ U, sh U → U.card ≤ 1) ∧ ∃ U, sh U ∧ U.card = 1) ∧
    ∃ p : I → ℝ,
      let row := fun (S : Finset X) (v : I → ℝ) =>
        ∑ i, if hit S i then v i else 0
      let mv := fun v : I → ℝ =>
        (∀ i, v i ≠ 0 → 0 < p i) ∧ ∀ t : T, ∑ h : X → Bool, v (t,h) = 0
      (∀ i, 0 ≤ p i) ∧ (∀ t : T, ∑ h : X → Bool, p (t,h) = 1) ∧
      (∀ i, 0 < p i ↔ i.2 ∈ H ∧ ∀ x ∈ i.1.val, i.2 x = false) ∧
      (∀ S : Finset X, S.card = 12 → (55:ℝ)/8 ≤ row S p) ∧
      ∃ (t : T) (B : Finset (Finset X)), B.card = N ∧
        (∀ S ∈ B, S.card = 12 ∧ (∃ h, 0 < p (t,h) ∧ hit S (t,h)) ∧
          ∀ u : T, ∃ h, 0 < p (u,h) ∧ ¬hit S (u,h)) ∧
        LinearIndependent ℝ (fun s : ↥B => fun v : {v : I → ℝ // mv v} => row s.val v.val)) := by
  classical
  intro N
  let n := 12+N
  refine ⟨n,by unfold n;omega,?_⟩
  intro X H sh T I hit
  let z : X → Bool := fun _ => false
  let single (x : X) : X → Bool := fun y => decide (y=x)
  have zz : z ∈ H := by simp [H,z]
  have ss (x : X) : single x ∈ H := by
    change (univ.filter fun y => single x y=true).card ≤ 1
    have e : (univ.filter fun y => single x y=true) = {x} := by ext y;simp [single]
    rw [e,card_singleton]
  have nx : (univ : Finset X).card = 12+N := by simp [X,n]
  obtain ⟨B,_,cb⟩ := exists_subset_card_eq (s:= (univ : Finset X)) (n:=11) (by omega)
  obtain ⟨U,ub,uc⟩ := exists_subset_card_eq (s:=B) (n:=3) (by omega)
  let t : T := ⟨U,uc⟩
  constructor
  · constructor
    · intro S h
      obtain ⟨y,hy,eq⟩ := h (fun _ => true)
      exact (card_le_card (show S ⊆ univ.filter (fun x => y x=true) from
        fun x hx => mem_filter.mpr ⟨mem_univ _,eq x hx⟩)).trans hy
    obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by omega)
    refine ⟨{x},?_,card_singleton x⟩
    intro f
    cases e : f x
    · exact ⟨z,zz,fun y h => by rw [mem_singleton.mp h,e]⟩
    exact ⟨single x,ss x,fun y h => by rw [mem_singleton.mp h,e];simp [single]⟩
  let K (u : T) := univ.filter fun f => f ∈ H ∧ ∀ x ∈ u.val, f x=false
  have mem (u : T) (f : X → Bool) : f ∈ K u ↔ f ∈ H ∧ ∀ x ∈ u.val, f x=false := by simp [K]
  have zin (u) : z ∈ K u := (mem _ _).mpr ⟨zz,fun _ _ => rfl⟩
  have sin (u : T) (x : X) (h : x ∉ u.val) : single x ∈ K u :=
    (mem _ _).mpr ⟨ss x,fun y hy => by simp [single,show y≠x by rintro rfl;contradiction]⟩
  let p : I → ℝ := fun i =>
    (if i.2=z then 1/2 else 0) + (if i.2 ∈ K i.1 then (1:ℝ)/2/(K i.1).card else 0)
  have size (u) : (0:ℝ)<(K u).card := by exact_mod_cast card_pos.mpr ⟨z,zin u⟩
  have half (u) : 1/2 ≤ p (u,z) := by simp [p,zin];positivity
  have support (u : T) f : 0 < p (u,f) ↔ f ∈ K u := by
    by_cases h : f ∈ K u
    · refine iff_of_true ?_ h
      change 0 < (if f=z then (1:ℝ)/2 else 0) + (if f ∈ K u then (1:ℝ)/2/(K u).card else 0)
      rw [ite_eq_left h]
      apply add_pos_of_nonneg_of_pos
      · split <;> norm_num
      exact div_pos (show (0:ℝ)<1/2 by norm_num) (size u)
    have e : f ≠ z := by rintro rfl;exact h (zin u)
    simp [p,h,e]
  refine ⟨p,?_⟩
  intro row mv
  have pn (i : I) : 0 ≤ p i := by unfold p;split_ifs <;> positivity
  refine ⟨pn,?_,fun i => (support i.1 i.2).trans (mem _ _),?_,?_⟩
  · intro u
    have s := size u
    simp only [p,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,← sum_filter]
    simp [sum_const,nsmul_eq_mul]
    try field_simp
    all_goals try ring
  · intro S hc
    let V := S.powersetCard 3
    let e : ↥V → I := fun a => (⟨a.val,(mem_powersetCard.mp a.property).2⟩,z)
    have cnt : V.card=220 := by rw [show V=S.powersetCard 3 from rfl,card_powersetCard,hc];decide
    have inj : Function.Injective e := fun x y h => Subtype.ext (congrArg (fun i : I => i.1.val) h)
    calc
      (55:ℝ)/8 ≤ ∑ _a : ↥V,(1/2:ℝ) := by simp [cnt];norm_num
      _ ≤ row S p := by
        unfold row
        apply sum_le_sum_of_injOn e inj.injOn (subset_univ _)
        · intro a _
          have h : hit S (e a) := ⟨(mem_powersetCard.mp a.property).1,fun _ _ => rfl⟩
          rw [ite_eq_left h];exact half _
        intro i _ _;split <;> simp [pn]
  have avail : N ≤ (univ \ B).card := by rw [card_sdiff_of_subset (subset_univ B)];omega
  obtain ⟨W,ws,wc⟩ := exists_subset_card_eq avail
  let E (x : X) := insert x B
  have free (x) (h : x ∈ W) : x ∉ B := (mem_sdiff.mp (ws h)).2
  have inj : Set.InjOn E (↑W : Set X) := by
    intro x hx y hy e
    have memx : x ∈ E y := by rw [←e];exact mem_insert_self _ _
    exact (mem_insert.mp memx).resolve_right (free x hx)
  let G := W.image E
  have good (S) (hs : S ∈ G) : S.card=12 ∧ hit S (t,z) := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    exact ⟨by rw [show E x=insert x B from rfl,card_insert_of_notMem (free x hx),cb],
      ub.trans (subset_insert _ _),fun _ _ => rfl⟩
  refine ⟨t,G,(card_image_of_injOn inj).trans wc,?_,?_⟩
  · intro S hs
    obtain ⟨cs,hz⟩ := good S hs
    refine ⟨cs,⟨z,(support t z).mpr (zin t),hz⟩,?_⟩
    intro u
    obtain ⟨x,hx⟩ := exists_mem_notMem_of_card_lt_card (show u.val.card<S.card by rw [u.property,cs];decide)
    exact ⟨single x,(support u _).mpr (sin u x hx.2),fun h => by simpa [single] using h.2 x hx.1⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c eq a
  obtain ⟨x,hx,ex⟩ := mem_image.mp a.property
  have sx := sin t x (fun h => free x hx (ub h))
  let v : I → ℝ := fun i => (if i=(t,z) then 1 else 0) - (if i=(t,single x) then 1 else 0)
  have valid : mv v := by
    constructor
    · intro i nz
      by_cases e : i=(t,z)
      · rw [e];exact (support t z).mpr (zin t)
      by_cases f : i=(t,single x)
      · rw [f];exact (support t _).mpr sx
      exact (nz (by simp [v,e,f])).elim
    intro u
    have ind (h : X → Bool) : (∑ f : X → Bool, if ((u,f):I)=(t,h) then (1:ℝ) else 0) =
        if u=t then 1 else 0 := by
      by_cases ut : u=t
      · subst u
        simp only [show ∀ f : X → Bool, (((t,f):I)=(t,h)) ↔ f=h from fun f => ⟨fun e => congrArg Prod.snd e, fun e => by rw [e]⟩]
        simp
      have no (f : X → Bool) : ((u,f):I) ≠ (t,h) := fun e => ut (congrArg Prod.fst e)
      simp [no,ut]
    unfold v
    rw [sum_sub_distrib,ind,ind,sub_self]
  have dual (b : ↥G) : row b.val v = if b=a then 1 else 0 := by
    have hz := (good b.val b.property).2
    have he : hit b.val (t,single x) ↔ b ≠ a := by
      constructor
      · intro hit' e
        subst b
        have xx : x ∈ a.val := ex ▸ (show x ∈ E x from mem_insert_self _ _)
        simpa [single] using hit'.2 x xx
      intro ne
      refine ⟨hz.1,?_⟩
      intro y hy
      have ny : y ≠ x := by
        rintro rfl
        obtain ⟨u,hu,eu⟩ := mem_image.mp b.property
        rw [←eu] at hy
        have xy := (mem_insert.mp hy).resolve_right (free _ hx)
        exact ne (Subtype.ext (eu.symm.trans (by rw [←xy,ex])))
      simp [single,ny]
    unfold row
    rw [←sum_filter]
    simp [v,sum_sub_distrib,hz,he]
    split <;> simp_all only [ne_eq,not_true_eq_false,not_false_eq_true,ite_true,ite_false,sub_zero,sub_self]
  have z0 := congrFun eq (⟨v,valid⟩ : {v // mv v})
  simp [sum_apply,dual] at z0
  exact z0
