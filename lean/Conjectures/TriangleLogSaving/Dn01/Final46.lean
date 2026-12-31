import Conjectures.TriangleLogSaving.Dn01.Lat46Row0
import Conjectures.TriangleLogSaving.Dn01.Lat46Row2
import Conjectures.TriangleLogSaving.Dn01.Lat46Row3
import Conjectures.TriangleLogSaving.Dn01.Lat46Row4
import Conjectures.TriangleLogSaving.Dn01.Lat46Row5

private lemma l23bad (r t : ℕ) (hr : r < 23) (ht : t ∈ ([0,2,3,4,5] : List ℕ))
    (y : ZMod 23 → ℤ) (hs : ∑ j, y j = 3)
    (hb : ∀ j, |y j| ≤ 2) (ha : 2*(∑ j, |y j|) ≤ 7 + l23corr y 0)
    (hc : ∀ h, l23corr y h = l23corr (l23v r t) h) : False := by
  have he : lrange r t := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · exact lcase161_0 r hr
    · exact lcase161_2 r hr
    · exact lcase161_3 r hr
    · exact lcase161_4 r hr
    · exact lcase161_5 r hr
  obtain ⟨x,hx⟩ := he
  exact ltest_ok r t x y hs ⟨hb,ha,hc⟩ hx



private def ev23u (u : ℕ → ℕ) (i : ZMod 23) : ℤ :=
  (evFold161 23 u i.val : ℤ) - 2

private lemma ev23sum (u : ℕ → ℕ) (hs : ∑ x ∈ Finset.range 46, u x = 49) :
    (∑ i, ev23u u i) = 3 := by
  unfold ev23u
  rw [Finset.sum_sub_distrib,← Nat.cast_sum,loVal,evFoldS161,Finset.sum_const,
    Finset.card_univ,ZMod.card,nsmul_eq_mul]
  change ((∑ x ∈ Finset.range 46, u x : ℕ) : ℤ) - (23 : ℕ)*2 = 3
  rw [hs]; decide

private lemma ev23cor (u : ℕ → ℕ) (hs : ∑ x ∈ Finset.range 46, u x = 49) (h : ZMod 23) :
    l23corr (ev23u u) h = (evCorr161 23 (evFold161 23 u) h.val : ℤ) - 104 := by
  let f := fun i : ZMod 23 => (evFold161 23 u i.val : ℤ)
  have hf : ∑ i, f i = 49 := by
    unfold f
    rw [← Nat.cast_sum,loVal,evFoldS161]
    exact_mod_cast hs
  have hf' : ∑ i, f (i+h) = 49 := (Equiv.sum_comp (Equiv.addRight h) f).trans hf
  have hc : ∑ i, f i * f (i+h) = (evCorr161 23 (evFold161 23 u) h.val : ℤ) := by
    unfold f evCorr161
    rw [← loVal (n:=23)]
    simp only [Nat.cast_sum,Nat.cast_mul,ZMod.val_add]
  change (∑ i, (f i-2)*(f (i+h)-2)) = _
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,hc,← Finset.mul_sum,← Finset.sum_mul,hf',hf,
    Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]
  ring

private def ev23tri (a b c i : ZMod 23) : ℤ :=
  (if i=0 then 6 else 0) - (if i=a then 1 else 0) - (if i=b then 1 else 0) -
    (if i=c then 1 else 0)

private lemma ev23v (v : ℕ → ℕ) (h0 : v 0=7) (h1 : ∀ x ∈ Finset.range 46, x ≠ 0 → v x ≤ 1)
    (hv : ((Finset.range 46).filter fun x => v x = 0).card = 3) :
    ∃ a b c : ZMod 23, a ≠ b ∧ ev23u v = ev23tri a b c := by
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hv
  have hi (j : ℕ) (hj : j < 46) :
      (v j : ℤ) = 1 + (if j=0 then 6 else 0) - (if j=a then 1 else 0) -
        (if j=b then 1 else 0) - (if j=c then 1 else 0) := by
    have hh : v j = 0 ↔ j=a ∨ j=b ∨ j=c := by
      have h := Finset.mem_filter (s:=Finset.range 46) (p:=fun x => v x=0) (a:=j)
      rw [he] at h
      simpa [hj] using h.symm
    have hj' := h1 j (Finset.mem_range.mpr hj)
    have hj'' : j=0 → v j=7 := fun h => by rw [h,h0]
    split_ifs <;> omega
  have hh (x) (hx : x ∈ ({a,b,c} : Finset ℕ)) : x < 46 :=
    Finset.mem_range.mp (Finset.mem_filter.mp (he.symm ▸ hx)).1
  have ha := hh a (by simp)
  have hb := hh b (by simp)
  have hc := hh c (by simp)
  have heq : ev23u v = ev23tri a b c := by
    funext i
    have hil := i.val_lt
    have h' (x : ℕ) (hx : x < 46) :
        (if i.val=x then 1 else 0 : ℤ) + (if 23+i.val=x then 1 else 0) =
          (if i=(x:ZMod 23) then 1 else 0) := by
      have h'' : i=(x:ZMod 23) ↔ i.val=x % 23 := by
        rw [← ZMod.val_natCast]
        exact (ZMod.val_injective 23).eq_iff.symm
      simp only [h'']
      split_ifs <;> omega
    unfold ev23u evFold161 ev23tri
    rw [Nat.cast_add, hi _ (by omega), hi _ (by omega),← h' a ha,← h' b hb,← h' c hc]
    simp only [ZMod.val_eq_zero, Nat.add_eq_zero_iff, show ¬ 23=0 by decide,false_and,ite_false]
    ring
  by_cases ab : (a:ZMod 23)=b
  · have ac : (a:ZMod 23) ≠ c := by
      intro e
      have e1 := congrArg ZMod.val ab
      have e2 := congrArg ZMod.val e
      simp only [ZMod.val_natCast] at e1 e2
      omega
    refine ⟨a,c,b,ac,?_⟩
    rw [heq]
    funext i;unfold ev23tri;ring
  · exact ⟨a,b,c,ab,heq⟩

private lemma ev23orbit (a b c : ZMod 23) (hab : a ≠ b) :
    ∃ x y z : ZMod 23, ∃ t ∈ ([0,2,3,4,5] : List ℕ), x ≠ y ∧
      z-x=(y-x)*t ∧ ev23tri a b c = ev23tri x y z := by
  have hr : ∀ u : ZMod 23, ∃ t ∈ ([0,2,3,4,5] : List ℕ),
      u=t ∨ 1-u=t ∨ u*t=1 ∨ u*(1-(t:ZMod 23))=1 ∨
        (1-u)*t=1 ∨ (1-u)*(1-(t:ZMod 23))=1 := by decide +kernel
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  let u := (c-a)/(b-a)
  have hu : u*(b-a)=c-a := div_mul_cancel₀ _ (sub_ne_zero.mpr hab.symm)
  obtain ⟨t,ht,h|h|h|h|h|h⟩ := hr u
  · exact ⟨a,b,c,t,ht,hab,by linear_combination (b-a)*h-hu,rfl⟩
  · exact ⟨b,a,c,t,ht,hab.symm,by linear_combination -(b-a)*h-hu,
      by funext i;unfold ev23tri;ring⟩
  · have hx : a ≠ c := by
      rintro e; rw [e] at hu
      have : u=0 := (mul_eq_zero.mp (hu.trans (sub_self c))).resolve_right
        (sub_ne_zero.mpr (e ▸ hab.symm))
      rw [this,zero_mul] at h;exact zero_ne_one h
    exact ⟨a,c,b,t,ht,hx,by linear_combination (t:ZMod 23)*hu-(b-a)*h,
      by funext i;unfold ev23tri;ring⟩
  · have hx : a ≠ c := by
      rintro e; rw [e] at hu
      have : u=0 := (mul_eq_zero.mp (hu.trans (sub_self c))).resolve_right
        (sub_ne_zero.mpr (e ▸ hab.symm))
      rw [this,zero_mul] at h;exact zero_ne_one h
    exact ⟨c,a,b,t,ht,hx.symm,by linear_combination (1-(t:ZMod 23))*hu-(b-a)*h,
      by funext i;unfold ev23tri;ring⟩
  · have hx : b ≠ c := by
      rintro e; rw [← e] at hu
      have : u=1 := mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (hu.trans (one_mul _).symm)
      rw [this,sub_self,zero_mul] at h;exact zero_ne_one h
    exact ⟨b,c,a,t,ht,hx,by linear_combination (t:ZMod 23)*hu+(b-a)*h,
      by funext i;unfold ev23tri;ring⟩
  · have hx : b ≠ c := by
      rintro e; rw [← e] at hu
      have : u=1 := mul_right_cancel₀ (sub_ne_zero.mpr hab.symm) (hu.trans (one_mul _).symm)
      rw [this,sub_self,zero_mul] at h;exact zero_ne_one h
    exact ⟨c,b,a,t,ht,hx.symm,by linear_combination (1-(t:ZMod 23))*hu+(b-a)*h,
      by funext i;unfold ev23tri;ring⟩

private lemma ev23norm (a b c : ZMod 23) (hab : a ≠ b) :
    ∃ d : ZMod 23, ∃ r t : ℕ, d ≠ 0 ∧ r < 23 ∧ t ∈ ([0,2,3,4,5] : List ℕ) ∧
      (fun i => ev23tri a b c (d*i)) = l23v r t := by
  obtain ⟨x,y,z,t,ht,hxy,hz,he⟩ := ev23orbit a b c hab
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  let d := y-x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  let r := x/d
  have hr : d*r=x := mul_div_cancel₀ _ hd
  have hr' : d*(r+1)=y := by rw [mul_add,hr,mul_one];unfold d;abel
  have ht' : d*(r+t)=z := by rw [mul_add,hr,show d*t=z-x from hz.symm];abel
  refine ⟨d,r.val,t,hd,r.val_lt,ht,?_⟩
  funext i
  rw [he]
  have hi (j) : d*i = d*j ↔ i=j := mul_right_inj' hd
  have h0 : d*i=0 ↔ i=0 := by simp [hd]
  simp only [ev23tri,l23v,ZMod.natCast_zmod_val,h0,← hr,← hr',← ht',hi]

private lemma ev23bound (w : ℕ → ℕ) (h2 : ∀ x ∈ Finset.range 46, w x ≤ 2)
    (hw : ((Finset.range 46).filter fun x => w x = 1).card = 7) :
    (∀ j, |ev23u w j| ≤ 2) ∧ (2 * ∑ j, |ev23u w j|) ≤ 7 + l23corr (ev23u w) 0 := by
  let f : ℕ → ℕ := fun x => if w x = 1 then 1 else 0
  have hb (i : ZMod 23) : |ev23u w i| ≤ 2 ∧
      2*|ev23u w i| ≤ (evFold161 23 f i.val : ℤ) + ev23u w i * ev23u w i := by
    have hi := i.val_lt
    have h := h2 _ (Finset.mem_range.mpr (show i.val < 46 by omega))
    have h' := h2 _ (Finset.mem_range.mpr (show 23+i.val < 46 by omega))
    unfold ev23u evFold161 f
    generalize w i.val = a at *
    generalize w (23+i.val) = b at *
    interval_cases a <;> interval_cases b <;> decide +kernel
  refine ⟨fun i => (hb i).1,?_⟩
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hb i).2)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Nat.cast_sum,loVal,evFoldS161] at hh
  have he : (∑ x ∈ Finset.range (2*23), f x) = 7 := by
    rw [Finset.card_filter] at hw;exact hw
  rw [he] at hh
  simpa only [l23corr,add_zero,Nat.cast_ofNat] using hh

private lemma ev23scale (a : ZMod 23 → ℤ) (d h : ZMod 23) (hd : d ≠ 0) :
    l23corr (fun i => a (d*i)) h = l23corr a (d*h) := by
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  unfold l23corr
  simp only [mul_add]
  exact Equiv.sum_comp (Equiv.mulLeft₀ d hd) (fun i => a i * a (i+d*h))

lemma evNo46 (v w : ℕ → ℕ) (hv : ∑ i ∈ Finset.range 46, v i = 49)
    (hw : ∑ i ∈ Finset.range 46, w i = 49)
    (h0 : v 0 = 7) (h1 : ∀ x ∈ Finset.range 46, x ≠ 0 → v x ≤ 1)
    (h2 : ∀ x ∈ Finset.range 46, w x ≤ 2)
    (hc : ∀ h ∈ Finset.range 46, evCorr161 46 v h = evCorr161 46 w h) : False := by
  obtain ⟨hW,hV⟩ := count161 46 v w (by decide) hv hw h0 h1 h2 (hc 0 (by decide))
  obtain ⟨a,b,c,hab,he⟩ := ev23v v h0 h1 (by omega)
  obtain ⟨d,r,t,hd,hr,ht,he'⟩ := ev23norm a b c hab
  have hz : (fun i => ev23u v (d*i)) = l23v r t := by rw [he];exact he'
  have hcc (h : ZMod 23) : l23corr (ev23u w) h = l23corr (ev23u v) h := by
    rw [ev23cor w hw,ev23cor v hv,evFoldEq161 23 v w hc _ (Finset.mem_range.mpr h.val_lt)]
  have : Fact (Nat.Prime 23) := ⟨by decide⟩
  obtain ⟨hb,ha⟩ := ev23bound w h2 hW
  refine l23bad r t hr ht (fun i => ev23u w (d*i)) ?_ (fun i => hb _) ?_ ?_
  · exact (Equiv.sum_comp (Equiv.mulLeft₀ d hd) (ev23u w)).trans (ev23sum w hw)
  · rw [ev23scale _ _ _ hd,mul_zero]
    have hs : (∑ j, |ev23u w (d*j)|) = ∑ j, |ev23u w j| :=
      Equiv.sum_comp (Equiv.mulLeft₀ d hd) (fun i => |ev23u w i|)
    rw [hs];exact ha
  · intro h
    rw [← hz,ev23scale _ _ _ hd,ev23scale _ _ _ hd,hcc]
