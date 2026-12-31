import Conjectures.TriangleLogSaving.Dn01.Small
import Conjectures.TriangleLogSaving.Dn01.Base

private def holeTrip161 (B : Finset ℕ) : List (ℕ × ℕ × ℕ) :=
  if B = {0,1,2,3,8,17,37} then [(2,21,25),(2,24,28),(4,23,25),(4,26,28),(19,21,43),(19,23,45),(22,24,43),(22,26,45)] else
  if B = {0,1,2,4,27,36,41} then [(1,17,19),(1,29,31),(2,18,19),(2,30,31),(16,17,45),(28,29,45)] else
  if B = {0,1,2,6,9,19,33} then [(1,12,26),(1,22,36),(11,12,33),(14,25,26),(14,35,36),(21,22,33)] else
  if B = {0,1,2,6,9,21,31} then [(1,14,25),(1,23,34),(11,24,25),(11,33,34),(13,14,36),(22,23,36)] else
  if B = {0,1,2,6,13,20,23} then [(1,9,16),(1,32,39),(7,15,16),(7,38,39),(8,9,40),(31,32,40)] else
  []

private def holeD161 (B : Finset ℕ) : List ℕ :=
  if B = {0,1,2,3,8,17,37} then [2,4,19,21,22,23,24,25,26,28,43,45] else
  if B = {0,1,2,4,27,36,41} then [1,2,16,17,18,19,28,29,30,31,45,46] else
  if B = {0,1,2,6,9,19,33} then [1,11,12,14,21,22,25,26,33,35,36,46] else
  if B = {0,1,2,6,9,21,31} then [1,11,13,14,22,23,24,25,33,34,36,46] else
  if B = {0,1,2,6,13,20,23} then [1,7,8,9,15,16,31,32,38,39,40,46] else
  []

private def holeDs161 (a b c : ℕ) : List ℕ :=
  [a,b,c,b-a,c-a,c-b,47-a,47-b,47-c,47-(b-a),47-(c-a),47-(c-b)]

private def holeTest161 (B : Finset ℕ) : Bool :=
  let D := holeD161 B
  (D.all fun a => D.all fun b => decide (b ≤ a) ||
    D.all fun c => decide (c ≤ b) || decide (46 ≤ c) ||
      !(D.all fun h => (holeDs161 a b c).contains h) ||
      (holeTrip161 B).contains (a,b,c)) &&
  ((holeTrip161 B).all fun t =>
    (List.range (47-t.2.2)).all fun i => i == 0 ||
      (holeRows161 B).contains (i,i+t.1,i+t.2.1,i+t.2.2))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8000 in
private lemma holeCheck161 : ∀ B ∈ ({{0,1,2,3,8,17,37},{0,1,2,4,27,36,41},{0,1,2,6,9,19,33},{0,1,2,6,9,21,31},{0,1,2,6,13,20,23}} : Finset (Finset ℕ)),
    (holeD161 B).toFinset.card = 12 ∧
    (∀ d ∈ (holeD161 B).toFinset,
      0 < d ∧ d < 47 ∧ ((B.filter fun x => (x+d) % 47 ∈ B).card % 2 = 0)) ∧
    holeTest161 B = true := by
  decide +kernel

private lemma holeShift161 (h : ℕ) (u : ℕ → ℕ) :
    ∑ i ∈ Finset.range 47, u ((i+h) % 47) = ∑ i ∈ Finset.range 47, u i := by
  let f := fun i : ℕ => (i+h) % 47
  have hm : Set.MapsTo f (↑(Finset.range 47)) (↑(Finset.range 47)) :=
    fun i _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hi : Set.InjOn f (↑(Finset.range 47)) := by
    intro x hx y hy hxy
    have hh : x + h ≡ y + h [MOD 47] := hxy
    exact (Nat.ModEq.add_right_cancel' h hh).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have hs := ((Finset.range 47).finite_toSet.injOn_iff_bijOn_of_mapsTo hm).mp hi
  exact Finset.sum_nbij f (fun _ hx => hm hx) hi hs.surjOn (fun _ _ => rfl)

private lemma holeParity161 (v w : ℕ → ℕ)
    (h0 : v 0 = 7)
    (h1 : ∀ x ∈ Finset.range 47, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 47, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 47, ∑ x ∈ Finset.range 47, v x * v ((x+h) % 47) =
      ∑ x ∈ Finset.range 47, w x * w ((x+h) % 47))
    (B : Finset ℕ) (hb : ((Finset.range 47).filter fun x => w x = 1) = B)
    (h : ℕ) (hh : h < 47)
    (he : (B.filter fun x => (x+h) % 47 ∈ B).card % 2 = 0) :
    ∃ i ∈ Finset.range 47, v i = 0 ∧ v ((i+h) % 47) = 0 := by
  let I := Finset.range 47
  have hw : (∑ i ∈ I, (w i * w ((i+h) % 47)) % 2) =
      (B.filter fun x => (x+h) % 47 ∈ B).card := by
    rw [Finset.card_filter,← hb, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    have hwi := h2 i hi
    have hm : (i+h) % 47 ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    have hwj := h2 _ hm
    simp only [Finset.mem_filter]
    rcases (show w i = 0 ∨ w i = 1 ∨ w i = 2 by omega) with e1|e1|e1 <;>
      rcases (show w ((i+h) % 47) = 0 ∨ w ((i+h) % 47) = 1 ∨ w ((i+h) % 47) = 2 by omega)
        with e2|e2|e2 <;> (simp [e1,e2]; try omega)
  have hm : (∑ i ∈ I, (v i * v ((i+h) % 47)) % 2) % 2 = 0 := by
    have e : (∑ i ∈ I, v i * v ((i+h) % 47)) = ∑ i ∈ I, w i * w ((i+h) % 47) :=
      hc h (Finset.mem_range.mpr hh)
    rw [← Finset.sum_nat_mod, e, Finset.sum_nat_mod, hw, he]
  let Z := fun i => if v i = 0 then 1 else 0
  have hs : ∑ i ∈ I, Z ((i+h) % 47) = ∑ i ∈ I, Z i := holeShift161 h Z
  by_contra! hf
  have sv : ∑ i ∈ I, ((v i * v ((i+h) % 47)) % 2 + Z i + Z ((i+h) % 47)) =
      ∑ _ ∈ I, (1:ℕ) := by
    apply Finset.sum_congr rfl
    intro i hi
    have ha (x) (hx : x ∈ I) : v x = 0 ∨ v x = 1 ∨ v x = 7 := by
      by_cases h : x = 0
      · simp [h,h0]
      · have := h1 x hx h; omega
    have hm' : (i+h) % 47 ∈ I := Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
    specialize hf i hi
    unfold Z
    rcases ha i hi with e1|e1|e1 <;> rcases ha _ hm' with e2|e2|e2 <;> (simp [e1,e2]; try omega)
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,hs,Finset.sum_const,
    smul_eq_mul,mul_one,show I.card = 47 by simp [I]] at sv
  omega

private lemma holeOrd161 (H : Finset ℕ) (hh : H.card = 4)
    (hp : ∀ x ∈ H, 0 < x ∧ x < 47) :
    ∃ i a b c : ℕ, 0 < i ∧ 0 < a ∧ a < b ∧ b < c ∧ i+c < 47 ∧
      H = {i,i+a,i+b,i+c} := by
  let e := H.orderEmbOfFin hh
  have h01 : e 0 < e 1 := e.strictMono (by decide)
  have h12 : e 1 < e 2 := e.strictMono (by decide)
  have h23 : e 2 < e 3 := e.strictMono (by decide)
  have h0 := (hp (e 0) (H.orderEmbOfFin_mem hh 0)).1
  have h3 := (hp (e 3) (H.orderEmbOfFin_mem hh 3)).2
  refine ⟨e 0, e 1-e 0, e 2-e 0, e 3-e 0, h0,by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le h01.le, Nat.add_sub_of_le (by omega : e 0 ≤ e 2),
    Nat.add_sub_of_le (by omega : e 0 ≤ e 3)]
  have he : Finset.image e Finset.univ = H := H.image_orderEmbOfFin_univ hh
  rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide] at he
  simpa only [Finset.image_insert, Finset.image_singleton] using he.symm

private lemma holeDist161 (i a b c d x : ℕ)
    (ha : 0 < a) (hb : a < b) (hc : b < c) (hi : i+c < 47) (hd : 0 < d) (hd' : d < 47)
    (hx : x ∈ ({i,i+a,i+b,i+c} : Finset ℕ))
    (hy : (x+d) % 47 ∈ ({i,i+a,i+b,i+c} : Finset ℕ)) :
    d ∈ holeDs161 a b c := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx hy
  rcases hx with hx|hx|hx|hx <;> rcases hy with hy|hy|hy|hy
  · exfalso; omega
  · rw [show d = a by omega]
    simp [holeDs161]
  · rw [show d = b by omega]
    simp [holeDs161]
  · rw [show d = c by omega]
    simp [holeDs161]
  · rw [show d = 47-(a) by omega]
    simp [holeDs161]
  · exfalso; omega
  · rw [show d = b-a by omega]
    simp [holeDs161]
  · rw [show d = c-a by omega]
    simp [holeDs161]
  · rw [show d = 47-(b) by omega]
    simp [holeDs161]
  · rw [show d = 47-(b-a) by omega]
    simp [holeDs161]
  · exfalso; omega
  · rw [show d = c-b by omega]
    simp [holeDs161]
  · rw [show d = 47-(c) by omega]
    simp [holeDs161]
  · rw [show d = 47-(c-a) by omega]
    simp [holeDs161]
  · rw [show d = 47-(c-b) by omega]
    simp [holeDs161]
  · exfalso; omega

private lemma holeMem161 (B : Finset ℕ) (ht : holeTest161 B = true)
    (D : List ℕ) (hD : D = holeD161 B) (h12 : D.toFinset.card = 12)
    (i a b c : ℕ) (hi : 0 < i) (hab : a < b) (hbc : b < c) (hic : i+c < 47)
    (hall : ∀ d ∈ D.toFinset, d ∈ holeDs161 a b c) :
    ({i,i+a,i+b,i+c} : Finset ℕ) ∈ (holeList B).toFinset := by
  have eq : D.toFinset = (holeDs161 a b c).toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · exact fun d hd => List.mem_toFinset.mpr (hall d hd)
    · rw [h12]
      exact List.toFinset_card_le _
  have ha : a ∈ holeD161 B := by rw [← hD, ← List.mem_toFinset,eq]; simp [holeDs161]
  have hb : b ∈ holeD161 B := by rw [← hD, ← List.mem_toFinset,eq]; simp [holeDs161]
  have hc : c ∈ holeD161 B := by rw [← hD, ← List.mem_toFinset,eq]; simp [holeDs161]
  have ht' := ht
  simp only [holeTest161,Bool.and_eq_true] at ht'
  have tab := List.all_eq_true.mp (List.all_eq_true.mp ht'.1 a ha) b hb
  rw [Bool.or_eq_true,decide_eq_true_eq] at tab
  have tac := List.all_eq_true.mp (tab.resolve_left (by omega)) c hc
  have hall' : (holeD161 B).all (fun h => (holeDs161 a b c).contains h) = true := by
    rw [List.all_eq_true, ← hD]
    exact fun d hd => List.contains_iff_mem.mpr (hall d (List.mem_toFinset.mpr hd))
  have t : (a,b,c) ∈ holeTrip161 B := by
    simpa only [hall',decide_eq_false (by omega : ¬ c ≤ b),
      decide_eq_false (by omega : ¬ 46 ≤ c),Bool.false_or,Bool.not_true,List.contains_iff_mem] using tac
  have r := List.all_eq_true.mp (List.all_eq_true.mp ht'.2 _ t) i (List.mem_range.mpr (by simp;omega))
  have r' : (i,i+a,i+b,i+c) ∈ holeRows161 B := by
    simpa [hi.ne'] using r
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,r',rfl⟩)
lemma holes161 (v w : ℕ → ℕ) (hv : (∑ x ∈ Finset.range 47, v x)=49)
    (hw : (∑ x ∈ Finset.range 47, w x)=49) (h0 : v 0 = 7)
    (h1 : ∀ x ∈ Finset.range 47, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 47, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 47, ∑ x ∈ Finset.range 47, v x * v ((x+h) % 47) =
      ∑ x ∈ Finset.range 47, w x * w ((x+h) % 47))
    (B : Finset ℕ) (hb : ((Finset.range 47).filter fun x => w x = 1) = B)
    (hb' : B ∈ ({{0,1,2,3,8,17,37},{0,1,2,4,27,36,41},{0,1,2,6,9,19,33},{0,1,2,6,9,21,31},{0,1,2,6,13,20,23}} : Finset (Finset ℕ))) :
    ((Finset.range 47).filter fun x => v x = 0) ∈ (holeList B).toFinset := by
  let H := (Finset.range 47).filter fun x => v x = 0
  have card : H.card + 43 = 47 :=
    (count161 47 v w (by decide) hv hw h0 h1 h2 (hc 0 (by decide))).2
  have hp (x : ℕ) (hx : x ∈ H) : 0 < x ∧ x < 47 := by
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hx
    have hn : x ≠ 0 := by rintro rfl;omega
    exact ⟨Nat.pos_of_ne_zero hn,Finset.mem_range.mp h⟩
  obtain ⟨i,a,b,c,hi,ha,hab,hbc,hic,he⟩ := holeOrd161 H (by omega) hp
  obtain ⟨h12,hd,ht⟩ := holeCheck161 B hb'
  change H ∈ _
  rw [he]
  refine holeMem161 B ht _ rfl h12 i a b c hi hab hbc hic ?_
  intro d hdm
  obtain ⟨hd0,hd47,hde⟩ := hd d hdm
  obtain ⟨x,hx,hv0,hv'⟩ := holeParity161 v w h0 h1 h2 hc B hb d hd47 hde
  have hm : x ∈ H := Finset.mem_filter.mpr ⟨hx,hv0⟩
  have hm' : (x+d) % 47 ∈ H :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by decide)),hv'⟩
  rw [he] at hm hm'
  exact holeDist161 i a b c d x ha hab hbc hic hd0 hd47 hm hm'
lemma norm161 (v w : ℕ → ℕ) (hv : (∑ x ∈ Finset.range 47, v x)=49)
    (hw : (∑ x ∈ Finset.range 47, w x)=49) (h0 : v 0 = 7)
    (h1 : ∀ x ∈ Finset.range 47, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 47, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 47, ∑ x ∈ Finset.range 47, v x * v ((x+h) % 47) =
      ∑ x ∈ Finset.range 47, w x * w ((x+h) % 47))
    (a b : ℕ) (ha : a < 47) (hb : b < 47) (hab : a ≠ b) :
    ∃ v' w' : ℕ → ℕ, (∑ x ∈ Finset.range 47, v' x)=49 ∧
      (∑ x ∈ Finset.range 47, w' x)=49 ∧ v' 0 = 7 ∧
      (∀ x ∈ Finset.range 47, x ≠ 0 → v' x ≤ 1) ∧
      (∀ x ∈ Finset.range 47, w' x ≤ 2) ∧
      (∀ h ∈ Finset.range 47, ∑ x ∈ Finset.range 47, v' x * v' ((x+h) % 47) =
        ∑ x ∈ Finset.range 47, w' x * w' ((x+h) % 47)) ∧
      (∀ x ∈ Finset.range 47, w' x = w ((a+(b+47-a)*x) % 47)) := by
  let d := b + 47 - a
  let f := fun (c x : ℕ) => (c + d*x) % 47
  have hd : Nat.gcd 47 d = 1 := (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 47)).mpr
    (by unfold d; omega)
  have hm (c : ℕ) : Set.MapsTo (f c) (↑(Finset.range 47)) (↑(Finset.range 47)) :=
    fun x _ => Finset.mem_range.mpr (Nat.mod_lt _ (by decide))
  have hi (c : ℕ) : Set.InjOn (f c) (↑(Finset.range 47)) := by
    intro x hx y hy h
    have hh : c + d*x ≡ c + d*y [MOD 47] := h
    exact (Nat.ModEq.cancel_left_of_coprime hd (Nat.ModEq.add_left_cancel' c hh)).eq_of_lt_of_lt
      (Finset.mem_range.mp hx) (Finset.mem_range.mp hy)
  have hs (c : ℕ) := ((Finset.range 47).finite_toSet.injOn_iff_bijOn_of_mapsTo (hm c)).mp (hi c)
  have sum (c : ℕ) (u : ℕ → ℕ) :
      ∑ x ∈ Finset.range 47, u (f c x) = ∑ x ∈ Finset.range 47, u x :=
    Finset.sum_nbij (f c) (fun _ hx => hm c hx) (hi c) (hs c).surjOn (fun _ _ => rfl)
  have corr (c h : ℕ) (u : ℕ → ℕ) :
      ∑ x ∈ Finset.range 47, u (f c x) * u (f c ((x+h) % 47)) =
      ∑ x ∈ Finset.range 47, u x * u ((x+d*h % 47) % 47) := by
    refine Finset.sum_nbij (f c) (fun _ hx => hm c hx) (hi c) (hs c).surjOn ?_
    intro x _
    have e : f c ((x+h) % 47) = (f c x + d*h % 47) % 47 := by
      unfold f
      rw [Nat.mod_add_mod, Nat.add_mod_mod, add_assoc, ← Nat.mul_add]
      exact (Nat.ModEq.refl c).add (Nat.ModEq.mul_left d (show (x+h) % 47 ≡ x+h [MOD 47] from Nat.mod_mod (x+h) 47))
    rw [e]
  refine ⟨fun x => v (f 0 x), fun x => w (f a x), (sum 0 v).trans hv, (sum a w).trans hw,
    ?_,?_,fun x hx => h2 _ (hm a hx),?_,fun _ _ => rfl⟩
  · simpa only [f,mul_zero,zero_add,Nat.zero_mod] using h0
  · intro x hx hne
    exact h1 _ (hm 0 hx) (fun h => hne (hi 0 hx (Finset.mem_range.mpr (by decide : 0 < 47))
      (h.trans (by simp [f]))))
  · intro h _
    exact (corr 0 h v).trans ((hc _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))).trans
      (corr a h w).symm)
