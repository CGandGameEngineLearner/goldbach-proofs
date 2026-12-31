import Mathlib
import Conjectures.TriangleLogSaving.Gc05.Core

namespace GCfive
variable {k : ℕ}

private def tabLine (δ : Bool) (r : ℤ) : Finset ℤ :=
  if δ then {-(r+1),0,r+1} else {-r,r}

private def tabBox (k : ℕ) (δ : Bool) (i : Fin 4) : Finset (X k) :=
  if δ then box3 k i else box2 k i

private def tabStep (b : Fin 3) : ℤ := ((b.val:ℤ)-1)*2

private noncomputable def tabSign (b : Fin 3) : ℝ := if b.val = 1 then -1 else 1

private theorem tabOne (δ : Bool) (z : ℤ) :
    (if z ∈ tabLine δ 3 then (1:ℝ) else 0) =
    ∑ b : Fin 3, tabSign b * (if z - tabStep b ∈ tabLine δ 1 then (1:ℝ) else 0) := by
  cases δ <;>
    norm_num [tabLine, Fin.sum_univ_succ, tabStep, tabSign] <;>
    split_ifs <;> first | omega | norm_num

private theorem tabMem (δ : Bool) (i : Fin 4) (x : X k) :
    x ∈ tabBox k δ i ↔
      ∀ (t : Fin 3) (j : Fin k), x (t,j) ∈ tabLine δ (if i.val = t.val then 3 else 1) := by
  cases δ <;> simp [tabLine, tabBox, box2, box3, box, Fintype.mem_piFinset, Prod.forall, cVec]

private theorem tabProd (p : Fin k → Prop) [DecidablePred p] :
    (if ∀ j, p j then (1:ℝ) else 0) = ∏ j, if p j then 1 else 0 := by
  rw [Finset.prod_ite_zero]
  simp

private theorem tabBoxIdentity (δ : Bool) (i : Fin 3) (x : X k) :
    (if x ∈ tabBox k δ i.castSucc then (1:ℝ) else 0) =
    ∑ a : Digit k, (∏ j, tabSign (a j)) *
      (if x - drift i a ∈ tabBox k δ 3 then (1:ℝ) else 0) := by
  let outer : Prop := ∀ t : Fin 3, t ≠ i → ∀ j : Fin k, x (t,j) ∈ tabLine δ 1
  have hm : x ∈ tabBox k δ i.castSucc ↔
      outer ∧ ∀ j, x (i,j) ∈ tabLine δ 3 := by
    rw [tabMem]
    simp only [Fin.val_castSucc, Fin.val_inj]
    constructor
    · intro h
      exact ⟨fun t ht j => by simpa [Ne.symm ht] using h t j, fun j => by simpa using h i j⟩
    · rintro ⟨ho,hi⟩ t j
      by_cases ht : t = i
      · subst t
        simpa using hi j
      · simpa [Ne.symm ht] using ho t ht j
  have hn (a : Digit k) : x - drift i a ∈ tabBox k δ 3 ↔
      outer ∧ ∀ j, x (i,j) - tabStep (a j) ∈ tabLine δ 1 := by
    have h3 (t : Fin 3) : (3 : Fin 4).val ≠ t.val := by
      change 3 ≠ t.val
      omega
    rw [tabMem]
    simp only [h3, ite_false, Pi.sub_apply, drift]
    constructor
    · intro h
      exact ⟨fun t ht j => by simpa [ht] using h t j, fun j => by simpa [tabStep] using h i j⟩
    · rintro ⟨ho,hi⟩ t j
      by_cases ht : t = i
      · subst t
        simpa [tabStep] using hi j
      · simpa [ht] using ho t ht j
  classical
  by_cases ho : outer
  · simp only [hm, hn, ho, true_and]
    rw [tabProd]
    simp_rw [tabOne]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.prod_mul_distrib, tabProd]
  · simp [hm,hn,ho]


noncomputable def tableWeight (a : Digit k) : ℝ :=
  ∏ j, if (a j).val = 1 then (-1:ℝ) else 1

private theorem tabFiber (t : ℤ) (q : Side) (i : Fin 4) (x : X k) :
    x ∈ fiber k i (t,q) ↔ x - offset k q ∈ tabBox k (decide (t = 2 ∨ t = 4)) i := by
  have hf : fiber k i (t,q) =
      (tabBox k (decide (t = 2 ∨ t = 4)) i).image (fun y => offset k q + y) := by
    simp only [fiber, tabBox, decide_eq_true_eq]
  rw [hf, Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rwa [add_sub_cancel_left]
  · intro h
    exact ⟨_,h,add_sub_cancel _ _⟩

theorem tablePlane (i : Fin 3) (v : Space k) :
    wExt (plane k i.castSucc) v = ∑ a : Digit k, tableWeight a *
      wExt (plane k 3) (v-(0,0,drift i a)) := by
  obtain ⟨t,q,x⟩ := v
  change (if (t,q,x) ∈ plane k i.castSucc then (1:ℝ) else 0) =
    ∑ a : Digit k, tableWeight a *
      (if (t-0,q-0,x-drift i a) ∈ plane k 3 then (1:ℝ) else 0)
  by_cases ht : (t,q) ∈ feet
  · have he (a : Digit k) : x - drift i a - offset k q = x - offset k q - drift i a := by
      abel_nf
    simp only [sub_zero, mem_plane, ht, true_and, tabFiber, he]
    exact tabBoxIdentity _ _ _
  · simp [mem_plane, ht]

def posTap (i : Fin 3) (a : Digit k) : Space k := (0,unitQ i.castSucc,drift i a)

def negTap (i : Fin 3) (a : Digit k) : Space k := (0,-unitQ i.castSucc,drift i a)

theorem tableBand (i : Fin 3) (v : Space k)
    (hd : Disjoint (pos k i.castSucc) (negs k i.castSucc)) :
    wExt (band k i.castSucc) v =
      ∑ a : Digit k, tableWeight a * (wExt (plane k 3) (v-posTap i a) +
        wExt (plane k 3) (v-negTap i a)) := by
  have hm : wExt (band k i.castSucc) v =
      wExt (plane k i.castSucc) (v-ray k i.castSucc) +
      wExt (plane k i.castSucc) (v+ray k i.castSucc) := by
    simp only [wExt, band, Finset.mem_union, ← mem_pos, ← mem_negs]
    by_cases hp : v ∈ pos k i.castSucc
    · have hn : v ∉ negs k i.castSucc := Finset.disjoint_left.mp hd hp
      simp [hp, hn]
    · simp [hp]
  have hp (a : Digit k) : ray k i.castSucc + (0,0,drift i a) = posTap i a := by
    change ((0:ℤ)+0,unitQ i.castSucc+0,0+drift i a) = _
    simp [posTap]
  have hn (a : Digit k) : (0,0,drift i a) - ray k i.castSucc = negTap i a := by
    change ((0:ℤ)-0,0-unitQ i.castSucc,drift i a-0) = _
    simp [negTap]
  rw [hm, tablePlane, tablePlane, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sub_add_eq_sub_sub, hp, ← hn,
    show v + ray k i.castSucc - (0,0,drift i a) = v - ((0,0,drift i a) - ray k i.castSucc) by
      abel_nf, mul_add]

end GCfive

namespace GCfive
variable {k : ℕ}

theorem posTap_base (i : Fin 3) (a : Digit k) : posTap i a ∈ baseSet k := by
  apply baseT
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_insert_self _ _⟩

theorem negTap_base (i : Fin 3) (a : Digit k) : negTap i a ∈ baseSet k := by
  apply baseT
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,Finset.mem_insert_of_mem
    (Finset.mem_singleton_self _)⟩

namespace Grid
variable (G : Grid k)

theorem ePosTap (i : Fin 3) (a : Digit k) :
    G.e (posTap i a) = digitVal G.R i a + (G.R:ℤ)^(3*k+i.val) := by
  have he : posTap i a = (0,0,drift i a) + ray k i.castSucc := by
    change _ = ((0:ℤ)+0,0+unitQ i.castSucc,drift i a+0)
    simp [posTap]
  rw [he, map_add, G.et, G.ep, Fin.val_castSucc]

theorem eNegTap (i : Fin 3) (a : Digit k) :
    G.e (negTap i a) = digitVal G.R i a - (G.R:ℤ)^(3*k+i.val) := by
  have he : negTap i a = (0,0,drift i a) - ray k i.castSucc := by
    change _ = ((0:ℤ)-0,0-unitQ i.castSucc,drift i a-0)
    simp [negTap]
  rw [he, map_sub, G.et, G.ep, Fin.val_castSucc]

private noncomputable def tableRead (z : ℤ) (F : Finset (Space k)) (s : Space k) : ℝ :=
  if ∃ x ∈ F, z = 2 * G.K + G.e (x+s) then 1 else 0

private theorem tableRead_eq {F : Finset (Space k)} (hf : F ⊆ baseSet k)
    {j : ℕ} (hj : 1 ≤ j) (s : Space k) (z t : ℤ)
    (ht : t + 2 * G.K + G.e s = z + (j:ℤ)*G.K) :
    zInd (F.image (G.put j)) t = G.tableRead z F s := by
  rw [zInd_apply, Finset.image_image, tableRead]
  apply if_congr _ rfl rfl
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_⟩
    change (G.put j x:ℤ) = t at h
    rw [G.put_eq hj (hf hx)] at h
    rw [map_add]
    omega
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,?_⟩
    change (G.put j x:ℤ) = t
    rw [G.put_eq hj (hf hx)]
    rw [map_add] at h
    omega

private theorem tableRead_at {v : Space k} (hv : v ∈ sumSet k) {F : Finset (Space k)}
    (hf : F ⊆ baseSet k) {s : Space k} (hs : s ∈ baseSet k) :
    G.tableRead (2 * G.K + G.e v) F s = wExt F (v-s) := by
  unfold tableRead wExt
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨x,hx,h⟩
    have he := G.sep hv (addSum (hf hx) hs) (add_left_cancel h)
    rwa [he, add_sub_cancel_right]
  · intro h
    exact ⟨_,h,by rw [sub_add_cancel]⟩

private theorem tableRead_out {z : ℤ} (hz : ¬ ∃ v ∈ sumSet k, z = 2 * G.K + G.e v)
    {F : Finset (Space k)} (hf : F ⊆ baseSet k) {s : Space k} (hs : s ∈ baseSet k) :
    G.tableRead z F s = 0 := by
  apply ite_eq_right
  rintro ⟨x,hx,h⟩
  exact hz ⟨_,addSum (hf hx) hs,h⟩

theorem tableH (i : Fin 3) (z : ℤ) :
    zInd (G.w i) z = GC.h k G.R i.val (zInd G.p) (z-G.K) := by
  have hp : plane k 3 ⊆ baseSet k := fun _ h => baseP h
  have hb : band k i.castSucc ⊆ baseSet k := fun _ h => baseE (bandE k _ h)
  have hw : zInd (G.w i) z = G.tableRead z (band k i.castSucc) 0 := by
    apply G.tableRead_eq hb (by decide : 1 ≤ 2)
    rw [map_zero, add_zero, Nat.cast_ofNat]
  have hpos (a : Digit k) :
      zInd G.p (z-G.K-digitVal G.R i a-(G.R:ℤ)^(3*k+i.val)) =
        G.tableRead z (plane k 3) (posTap i a) := by
    apply G.tableRead_eq hp (by decide : 1 ≤ 1)
    rw [G.ePosTap, Nat.cast_one, one_mul]
    omega
  have hneg (a : Digit k) :
      zInd G.p (z-G.K-digitVal G.R i a+(G.R:ℤ)^(3*k+i.val)) =
        G.tableRead z (plane k 3) (negTap i a) := by
    apply G.tableRead_eq hp (by decide : 1 ≤ 1)
    rw [G.eNegTap, Nat.cast_one, one_mul]
    omega
  change zInd (G.w i) z = ∑ a : Digit k, tableWeight a *
    (zInd G.p (z-G.K-digitVal G.R i a-(G.R:ℤ)^(3*k+i.val)) +
     zInd G.p (z-G.K-digitVal G.R i a+(G.R:ℤ)^(3*k+i.val)))
  simp only [hw,hpos,hneg]
  by_cases hz : ∃ v ∈ sumSet k, z = 2 * G.K + G.e v
  · obtain ⟨v,hv,rfl⟩ := hz
    rw [G.tableRead_at hv hb (baseZ k), sub_zero, tableBand i v (noOverlap k i)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [G.tableRead_at hv hp (posTap_base i a), G.tableRead_at hv hp (negTap_base i a)]
  · rw [G.tableRead_out hz hb (baseZ k)]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [G.tableRead_out hz hp (posTap_base i a), G.tableRead_out hz hp (negTap_base i a),
      zero_add, mul_zero]

end Grid
end GCfive

namespace GCfive.Grid
open scoped Classical
variable {k : ℕ} (G : Grid k)

theorem tableCost (hp : G.p.Nonempty) :
    ∀ b, cost ![G.w 0,G.w 1,G.w 2,G.p] b ↔ 3*2^k ≤ b := by
  apply costIff G.hR hp _ (G.K:ℤ) rfl
  intro i hi z
  fin_cases i
  · exact G.tableH 0 z
  · exact G.tableH 1 z
  · exact G.tableH 2 z
  · exact False.elim ((by decide : ¬ (3:ℕ) < 3) hi)

theorem tableTail {B : Finset ℕ} {l m : ℝ} (hp : G.p.Nonempty)
    (h : LPData G.p G.q G.ee B G.nn G.d G.w l m) :
    let fam := family G.p G.q G.ee G.nn
    fam.card = 3 ∧
    (∀ W ∈ fam, ∃ C : Finset ℤ, ∃ f : ℤ → ℝ, ∀ z : ℤ,
      (if z ∈ G.ee.image (fun x => (x:ℤ)) then one W z.toNat else 0) =
      ∑ j ∈ C, f j * (if z-j ∈ G.p.image (fun x => (x:ℤ)) then (1:ℝ) else 0)) ∧
    ∃ S : Fin 4 → Finset ℕ,
      (S 3 = G.p ∧ S 0 ∈ fam ∧ S 1 ∈ fam ∧ S 2 ∈ fam ∧
       S 0 ≠ S 1 ∧ S 1 ≠ S 2 ∧ S 0 ≠ S 2) ∧ ∀ b, cost S b ↔ 3*2^k ≤ b := by
  intro fam
  refine ⟨h.card, ?_, ![G.w 0,G.w 1,G.w 2,G.p], ?_, G.tableCost hp⟩
  · intro W hw
    obtain ⟨i,rfl⟩ := (h.mem W).mp hw
    exact repForTable (G.wsub i) (G.tableH i)
  · exact ⟨rfl, h.table 0, h.table 1, h.table 2, h.inj.ne (by decide : (0:Fin 3) ≠ 1),
      h.inj.ne (by decide : (1:Fin 3) ≠ 2), h.inj.ne (by decide : (0:Fin 3) ≠ 2)⟩

end GCfive.Grid

namespace GCfive
open scoped Classical

def pair (P E : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
  let Pz := P.image (fun x => (x:ℤ))
  let Ez := E.image (fun x => (x:ℤ))
  let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
  let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
   ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
     ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
     ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)

end GCfive

namespace GCfive

variable {k : ℕ}

theorem pairTag {v : Space k} (hv : v ∈ unionE k) : 1 ≤ v.1 ∧ v.1 ≤ 32 := by
  have hr : ∀ p ∈ feet, 1 ≤ p.1 ∧ p.1 ≤ 32 := by decide +kernel
  obtain ⟨t,q,x⟩ := v
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hv
  rw [band, Finset.mem_union, mem_pos3, mem_negs3] at hi
  rcases hi with h|h
  · exact hr _ h.1
  exact hr _ h.1

theorem pairHead {x : X k} (hx : x ∈ box2 k 3) : (1,0,x) ∈ plane k 3 := by
  rw [mem_plane]
  exact ⟨by decide +kernel,by simpa [fiber,offset] using hx⟩

theorem pairTail (k : ℕ) : ∃ v ∈ plane k 3, v.1 = 32 := by
  let q := -unitQ 1
  let y := cVec k 3
  have hy : y ∈ box2 k 3 := bx2Mem.mpr (fun _ => .inr rfl)
  refine ⟨(32,q,offset k q + y),?_,rfl⟩
  rw [mem_plane]
  refine ⟨by decide +kernel,Finset.mem_image.mpr ⟨y,?_,rfl⟩⟩
  simpa using hy

theorem pairBox (hk : 0 < k) (i : Fin 4) (y : X k)
    (hy : ∀ x ∈ box2 k 3, x+y ∈ box2 k i) : y = 0 ∧ i = 3 := by
  have h1 : (1 : X k) ∈ box2 k 3 := bx2Mem.mpr fun a => .inr (axisD a).symm
  have h2 : (-1 : X k) ∈ box2 k 3 := bx2Mem.mpr fun a => .inl (congrArg Neg.neg (axisD a).symm)
  have h (a : Axis k) : y a = 0 ∧ cVec k i a = 1 := by
    have h₁ := bx2Mem.mp (hy _ h1) a
    have h₂ := bx2Mem.mp (hy _ h2) a
    have hr := axisRadius i a
    simp only [Pi.add_apply,Pi.neg_apply,Pi.one_apply] at h₁ h₂
    omega
  refine ⟨funext fun a => (h a).1,?_⟩
  by_contra hi
  let j : Fin 3 := ⟨i.val,by omega⟩
  have eq := (h (j,⟨0,hk⟩)).2
  simp [cVec,j] at eq

theorem completeShift (hk : 0 < k) (z : Space k)
    (hz : ∀ v ∈ plane k 3, v+z ∈ unionE k) :
    z = ray k 3 ∨ z = -ray k 3 := by
  obtain ⟨t,q,y⟩ := z
  have hn : 1 ≤ 1+t :=
    (pairTag (hz _ (pairHead (show cVec k 3 ∈ box2 k 3 from bx2Mem.mpr fun _ => .inr rfl)))).1
  obtain ⟨v,hv,hv'⟩ := pairTail k
  have hm : v.1+t ≤ 32 := (pairTag (hz v hv)).2
  have h0 : t = 0 := by omega
  subst t
  have hit (x : X k) (hx : x ∈ box2 k 3) : (1,q,x+y) ∈ unionE k := by
    have h := hz _ (pairHead hx)
    change (1+(0:ℤ),0+q,x+y) ∈ unionE k at h
    simpa only [zero_add,add_zero] using h
  obtain ⟨i,hi,_⟩ := (early_union (by decide : (1:ℤ) ∈ early) _ _).mp
    (hit (cVec k 3) (bx2Mem.mpr fun _ => .inr rfl))
  have hbox := pairBox hk i y (fun x hx => (anchorE i q hi (x+y)).1.mp (hit x hx))
  rcases hbox with ⟨rfl,rfl⟩
  rcases hi with rfl|rfl
  · exact .inl rfl
  exact .inr (by simp [ray])

end GCfive

namespace GCfive

def zList (A : Finset ℕ) := A.image (fun x : ℕ => (x:ℤ))

namespace Grid
variable {k : ℕ} (G : Grid k)

theorem pairExhaust (hk : 0 < k) (l : ℤ) (hl : ∀ p ∈ zList G.p, p+l ∈ zList G.ee) :
    l = G.K + G.e (ray k 3) ∨ l = G.K - G.e (ray k 3) := by
  have lift (v : Space k) (hv : v ∈ plane k 3) :
      ∃ u ∈ unionE k, (G.K:ℤ) + G.e v + l = 2*G.K + G.e u := by
    have h := hl (G.put 1 v) (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hv))
    obtain ⟨x,hx,h⟩ := Finset.mem_image.mp h
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
    refine ⟨u,hu,?_⟩
    simpa only [G.put_eq (by decide : 1 ≤ 1) (baseP hv),
      G.put_eq (by decide : 1 ≤ 2) (baseE hu),Nat.cast_ofNat,Nat.cast_one,one_mul] using h.symm
  obtain ⟨v,hv,_⟩ := pairTail k
  obtain ⟨u,hu,he⟩ := lift v hv
  have shift (x : Space k) (hx : x ∈ plane k 3) : x+(u-v) ∈ unionE k := by
    obtain ⟨y,hy,he'⟩ := lift x hx
    have h := G.esum (baseP hx) (baseE hu) (baseE hy) (baseP hv) (by omega)
    rwa [← add_sub_assoc,h,add_sub_cancel_right]
  have he' : l = (G.K:ℤ)+G.e (u-v) := by rw [map_sub]; omega
  rw [he']
  rcases completeShift hk _ shift with h|h
  · left; rw [h]
  right
  rw [h,map_neg,sub_eq_add_neg]

theorem pairImage (v : Space k)
    (hs : ∀ x ∈ plane k 3, x+v ∈ unionE k) :
    (zList G.p).image (fun x => x+(G.K+G.e v)) =
      zList (((plane k 3).image (·+v)).image (G.put 2)) := by
  simp only [zList,p,Finset.image_image]
  refine Finset.image_congr fun x hx => ?_
  change (G.put 1 x : ℤ) + (G.K+G.e v) = G.put 2 (x+v)
  rw [G.put_eq (by decide) (baseP hx),G.put_eq (by decide) (baseE (hs x hx)),map_add]
  push_cast
  ring

theorem pairPlus :
    (zList G.p).image (fun x => x+(G.K+G.e (ray k 3))) = zList G.dp :=
  G.pairImage _ (fun _ hx => posE k 3 (Finset.mem_image_of_mem (fun y => y+ray k 3) hx))

theorem pairMinus :
    (zList G.p).image (fun x => x+(G.K-G.e (ray k 3))) = zList G.dn := by
  have h := G.pairImage (-ray k 3) (fun x hx => negE k 3 (by
    rw [← sub_eq_add_neg]
    exact Finset.mem_image_of_mem (fun y => y-ray k 3) hx))
  simpa only [map_neg,← sub_eq_add_neg,dn,negs] using h

theorem overlapEq : (zList G.dp ∩ zList G.dn).card = (pos k 3 ∩ negs k 3).card := by
  have hi : Set.InjOn (G.put 2) (↑(pos k 3) ∪ ↑(negs k 3)) := by
    refine (G.pinj (by decide : 1 ≤ 2)).mono ?_
    rintro x (hx|hx)
    · exact baseE (posE k 3 hx)
    exact baseE (negE k 3 hx)
  have hi' : Set.InjOn (G.put 2) (↑(pos k 3 ∩ negs k 3)) := by
    intro x hx y hy he
    exact hi (Or.inl (Finset.mem_inter.mp hx).1) (Or.inl (Finset.mem_inter.mp hy).1) he
  have hc : Function.Injective (fun x : ℕ => (x:ℤ)) := Int.ofNat_injective
  rw [zList,zList,← Finset.image_inter _ _ hc,
    Finset.card_image_of_injective _ hc,
    dp,dn,← Finset.image_inter_of_injOn _ _ hi,Finset.card_image_iff.mpr hi']

end Grid
end GCfive

namespace GCfive.Grid
variable {k : ℕ} (G : Grid k)

theorem pairWith (hk : 0 < k) (ho : (pos k 3 ∩ negs k 3).card = 2) :
    GCfive.pair G.p G.ee (fun x => G.d x / 2) := by
  let j : ℤ := G.K + G.e (ray k 3)
  let l : ℤ := G.K - G.e (ray k 3)
  have ne : j ≠ l := by
    have hr := G.hR
    have hp : (0 : ℤ) < G.R := by
      have ha : 0 < 200*3^k := by positivity
      omega
    have he := G.ep 3
    have hz : 0 < G.e (ray k 3) := by rw [he]; positivity
    unfold j l
    omega
  have sub {s : ℤ} {A : Finset ℕ}
      (h : (zList G.p).image (fun x => x+s) = zList A) (hs : A ⊆ G.ee) :
      ∀ p ∈ zList G.p, p+s ∈ zList G.ee := by
    apply Finset.image_subset_iff.mp
    rw [h]
    exact Finset.image_subset_image hs
  have trans (z : ℤ) {s : ℤ} {A : Finset ℕ}
      (h : (zList G.p).image (fun x => x+s) = zList A) :
      (z-s ∈ zList G.p ↔ z ∈ zList A) := by
    rw [← h,Finset.mem_image]
    exact ⟨fun h' => ⟨_,h',sub_add_cancel _ _⟩, by rintro ⟨x,hx,rfl⟩; simpa using hx⟩
  unfold GCfive.pair
  dsimp only
  rw [rawZImage G.p,rawZImage G.ee]
  refine ⟨j,l,ne,sub G.pairPlus G.dpsub,sub G.pairMinus G.dnsub,
    G.pairExhaust hk,?_,?_⟩
  · change ((zList G.p).image (fun x => x+j) ∩ (zList G.p).image (fun x => x+l)).card = 2
    rw [G.pairPlus,G.pairMinus,G.overlapEq,ho]
  intro z
  change 2 * (if z ∈ zList G.ee then G.d z.toNat / 2 else 0) =
    (if z-j ∈ zList G.p then 1 else 0) + (if z-l ∈ zList G.p then 1 else 0)
  simp only [j,l,trans z G.pairPlus,trans z G.pairMinus]
  have hp := oneZExtension G.dpsub z
  have hn := oneZExtension G.dnsub z
  rw [zInd_apply] at hp hn
  unfold zList
  rw [← hp,← hn]
  unfold d
  split <;> ring

end GCfive.Grid

namespace GCfive

theorem Grid.pair {k : ℕ} (G : Grid k) (hk : 0 < k) :
    GCfive.pair G.p G.ee (fun x => G.d x / 2) :=
  G.pairWith hk (dOverlap k)

end GCfive

namespace GCfive.Grid
noncomputable section

variable {k : ℕ} (G : Grid k)

def b := (scoreSet k).image (G.put 2)

theorem bsub : G.b ⊆ G.ee := Finset.image_subset_image (scoreSub k)

theorem pcard : G.p.card = 11*2^(3*k)+2*3^(3*k) := by
  have hi : Set.InjOn (G.put 1) (↑(plane k 3)) :=
    (G.pinj (by decide : 1 ≤ 1)).mono fun _ hx => baseP hx
  rw [p,Finset.card_image_of_injOn hi,planeCard]

theorem scoreTransfer {F : Finset (Space k)} (hf : F ⊆ unionE k) :
    (F.image (G.put 2) ∩ G.b).card = (F ∩ scoreSet k).card := by
  have he : F.image (G.put 2) ∩ G.b = (F ∩ scoreSet k).image (G.put 2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx,hb⟩ := Finset.mem_inter.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      have hs : scoreSet k ⊆ baseSet k := fun _ h => baseE (scoreSub k h)
      have hys := (G.image_mem (by decide : 1 ≤ 2) hs (baseE (hf hy))).mp hb
      exact Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr ⟨hy,hys⟩,rfl⟩
    · intro hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).1,
        Finset.mem_image_of_mem _ (Finset.mem_inter.mp hy).2⟩
  have hi : Set.InjOn (G.put 2) (↑(F ∩ scoreSet k : Finset (Space k))) :=
    (G.pinj (by decide : 1 ≤ 2)).mono fun _ hx => baseE (hf (Finset.mem_inter.mp hx).1)
  rw [he,Finset.card_image_of_injOn hi]

theorem wscore (i : Fin 3) : ((G.w i ∩ G.b).card : ℝ) = (3:ℝ)^(3*k) := by
  rw [w,G.scoreTransfer (bandE k _),scoreW]
  push_cast
  rfl

theorem dscore : val G.ee G.b G.d = 2*(2:ℝ)^(3*k)+4*(3:ℝ)^(3*k) := by
  change ∑ x ∈ G.ee ∩ G.b, (one G.dp x + one G.dn x) = _
  rw [Finset.sum_add_distrib]
  change val G.ee G.b (one G.dp) + val G.ee G.b (one G.dn) = _
  rw [valOne G.dpsub,valOne G.dnsub,dp,dn,
    G.scoreTransfer (posE k 3),G.scoreTransfer (negE k 3)]
  exact_mod_cast scoreD k

theorem dbox : ∀ x ∈ G.ee, 0 ≤ G.d x ∧ G.d x ≤ 2 := by
  intro x _
  by_cases hp : x ∈ G.dp <;> by_cases hn : x ∈ G.dn <;> norm_num [d,one,hp,hn]

end
end GCfive.Grid

namespace GCfive.Grid

theorem finalNum {k : ℕ} (G : Grid k) :
    (G.p.card : ℝ) ≤ 50 * ((2:ℝ)^(3*k)+2*(3:ℝ)^(3*k) - 3*(3:ℝ)^(3*k)/2) ∧
    (G.p.card : ℝ) ≤ 50 * (3*(3:ℝ)^(3*k)/2 - (3:ℝ)^(3*k)) ∧
    2 * (3*(3:ℝ)^(3*k)/2) = 3*(3:ℝ)^(3*k) := by
  have hc : (G.p.card : ℝ) = 11*(2:ℝ)^(3*k)+2*(3:ℝ)^(3*k) := by
    exact_mod_cast G.pcard
  have hp : (0:ℝ) ≤ 2^(3*k) := by positivity
  have hl : (2:ℝ)^(3*k) ≤ 3^(3*k) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  exact ⟨by linarith only [hc,hp,hl], by linarith only [hc,hp,hl], by ring⟩

end GCfive.Grid

namespace GCfive
noncomputable section
variable {k : ℕ}

def dv (k : ℕ) (x : Space k) := wExt (pos k 3) x + wExt (negs k 3) x

theorem dv_anchor (q : Side) (x : X k) :
    dv k (1,q,x) = wExt (band k 3) (1,q,x) := by
  have ht : (1 : ℤ) ∈ early := by decide
  have dis : (1,q,x) ∈ pos k 3 → (1,q,x) ∉ negs k 3 := by
    intro hp hn
    rw [mem_pos3, early_feet ht] at hp
    rw [mem_negs3, early_feet ht] at hn
    exact ray_ne 3 3 ((sub_eq_zero.mp hp.1).symm.trans (eq_neg_of_add_eq_zero_left hn.1))
  unfold dv wExt band
  simp only [Finset.mem_union]
  by_cases hp : (1,q,x) ∈ pos k 3
  · simp [hp,dis hp]
  · simp [hp]

theorem sum_anchor (c : Fin 4 → ℝ) (i : Fin 4) (q : Side)
    (hq : q = unitQ i ∨ q = -unitQ i) (x : X k) (hx : x ∈ fiber k i (1,0)) :
    c 3 * dv k (1,q,x) +
        (∑ j : Fin 3, c j.castSucc * wExt (band k j.castSucc) (1,q,x)) = c i := by
  have ht : (1 : ℤ) ∈ early := by decide
  have h : (∑ j : Fin 4, c j * wExt (band k j) (1,q,x)) = c i := by
    rw [Finset.sum_eq_single i]
    · have hi : (1,q,x) ∈ band k i := (early_band ht i q x).mpr ⟨hq,hx⟩
      simp [wExt,hi]
    · intro j _ hj
      have h' : (1,q,x) ∉ band k j :=
        fun hmem => hj (ray_ind ((early_band ht j q x).mp hmem).1 hq)
      simp [wExt,h']
    · simp
  rw [Fin.sum_univ_castSucc] at h
  rw [dv_anchor,add_comm]
  exact h

theorem spanVec (w : Space k → ℝ) (hs : ∀ z, z ∉ unionE k → w z = 0)
    (hc : corrSym w) (hd : corrSym (dv k))
    (hw : ∀ i : Fin 3, corrSym (wExt (band k i.castSucc))) :
    ∃ (a : ℝ) (y : Fin 3 → ℝ), ∀ x, w x = a * dv k x + ∑ i, y i * wExt (band k i.castSucc) x := by
  obtain ⟨c,hc'⟩ := anchorValues w (fun z hz => Classical.byContradiction fun he => hz (hs z he))
    (cross21 hs hc) (cross41 hs hc) (cross42 hs hc)
  let b (x : Space k) := ∑ i : Fin 3, c i.castSucc * wExt (band k i.castSucc) x
  let f (x : Space k) := w x - (c 3 * dv k x + b x)
  have fs : ∀ z, z ∉ unionE k → f z = 0 := by
    intro z hz
    have hb (i : Fin 4) : z ∉ band k i :=
      fun h => hz (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩)
    have hp : z ∉ pos k 3 := fun h => hb 3 (Finset.mem_union_left _ h)
    have hn : z ∉ negs k 3 := fun h => hb 3 (Finset.mem_union_right _ h)
    simp [f,b,dv,wExt,hb,hp,hn,hs z hz]
  have fc : corrSym f := by
    intro z
    have hb : (∑ p ∈ plane k 3, b (p+z)) = ∑ p ∈ plane k 3, b (p-z) := by
      unfold b
      rw [Finset.sum_comm,Finset.sum_comm (s := plane k 3)]
      exact Finset.sum_congr rfl fun i _ => by rw [← Finset.mul_sum,← Finset.mul_sum,hw i z]
    simp only [f,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      hb,hc z,hd z]
  have fa : ∀ q z, f (1,q,z) = 0 := by
    intro q z
    by_cases hm : (1,q,z) ∈ unionE k
    · obtain ⟨i,hq,hz⟩ := (early_union (by decide : (1 : ℤ) ∈ early) q z).mp hm
      have hbox := (anchorE i q hq z).1.mp hm
      exact sub_eq_zero.mpr ((hc' i q hq z hbox).trans (sum_anchor c i q hq z hz).symm)
    · exact fs _ hm
  exact ⟨c 3,fun i => c i.castSucc,fun x => sub_eq_zero.mp (residual fs fc fa x)⟩

end
end GCfive

namespace GCfive
variable {k : ℕ}

def anchorPt (k : ℕ) (i : Fin 4) : Space k := (1,unitQ i,cVec k i)

theorem anchorBand (k : ℕ) (i j : Fin 4) : anchorPt k i ∈ band k j ↔ i = j := by
  rw [anchorPt, early_band (by decide : (1:ℤ) ∈ early)]
  constructor
  · intro h
    exact ray_ind (.inl rfl) h.1
  · rintro rfl
    refine ⟨.inl rfl,?_⟩
    norm_num [fiber,offset,box2,box,Fintype.mem_piFinset]

theorem anchorUnion (k : ℕ) (i : Fin 4) : anchorPt k i ∈ unionE k :=
  bandE k i ((anchorBand k i i).mpr rfl)

def feetOut (i : Fin 3) : Finset Foot :=
  (feet.image fun p => (p.1,p.2+unitQ i.castSucc)) ∪
  (feet.image fun p => (p.1,p.2-unitQ i.castSucc))

theorem bandFeet {z : Space k} (i : Fin 3) (h : z ∈ band k i.castSucc) :
    (z.1,z.2.1) ∈ feetOut i := by
  obtain ⟨t,q,x⟩ := z
  rw [band,Finset.mem_union,mem_pos3,mem_negs3] at h
  rcases h with h|h
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(t,q-unitQ i.castSucc),h.1,by simp⟩)
  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(t,q+unitQ i.castSucc),h.1,by simp⟩)

theorem feetNoTri : feetOut 0 ∩ feetOut 1 ∩ feetOut 2 = ∅ := by decide +kernel

theorem noTriVec {z : Space k} (h0 : z ∈ band k (0 : Fin 3).castSucc)
    (h1 : z ∈ band k (1 : Fin 3).castSucc) (h2 : z ∈ band k (2 : Fin 3).castSucc) :
    False := by
  have he : (z.1,z.2.1) ∈ feetOut 0 ∩ feetOut 1 ∩ feetOut 2 :=
    Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨bandFeet 0 h0,bandFeet 1 h1⟩,bandFeet 2 h2⟩
  rw [feetNoTri] at he
  exact Finset.notMem_empty _ he

namespace Grid
variable (G : Grid k)

theorem pne : G.p.Nonempty := by
  rw [← Finset.card_pos,G.pcard]
  positivity

theorem onPut {F : Finset (Space k)} (hf : F ⊆ unionE k) {x : Space k} (hx : x ∈ unionE k) :
    one (F.image (G.put 2)) (G.put 2 x) = wExt F x := by
  have hs : F ⊆ baseSet k := fun _ h => baseE (hf h)
  simp only [one,wExt,G.image_mem (by decide : 1 ≤ 2) hs (baseE hx)]

theorem dOnPut {x : Space k} (hx : x ∈ unionE k) : G.d (G.put 2 x) = dv k x := by
  rw [d,dp,dn,G.onPut (posE k 3) hx,G.onPut (negE k 3) hx]
  rfl

theorem wOnPut (i : Fin 3) {x : Space k} (hx : x ∈ unionE k) :
    G.put 2 x ∈ G.w i ↔ x ∈ band k i.castSucc :=
  G.image_mem (by decide : 1 ≤ 2) (fun _ h => baseE (bandE k _ h)) (baseE hx)

theorem danchor : ∃ x ∈ G.ee, G.d x = 1 ∧ ∀ i, x ∉ G.w i := by
  have hz := anchorUnion k 3
  refine ⟨G.put 2 (anchorPt k 3),Finset.mem_image_of_mem _ hz,?_,?_⟩
  · rw [G.dOnPut hz,anchorPt,dv_anchor]
    exact ite_eq_left ((anchorBand k 3 3).mpr rfl)
  · intro i hi
    exact i.castSucc_ne_last ((anchorBand _ _ _).mp ((G.wOnPut i hz).mp hi)).symm

theorem wanchor : ∀ i, ∃ x ∈ G.w i, G.d x = 0 ∧ ∀ j, j ≠ i → x ∉ G.w j := by
  intro i
  have hz := anchorUnion k i.castSucc
  refine ⟨G.put 2 (anchorPt k i.castSucc),(G.wOnPut i hz).mpr ((anchorBand _ _ _).mpr rfl),?_,?_⟩
  · rw [G.dOnPut hz,anchorPt,dv_anchor]
    exact ite_eq_right (fun e => i.castSucc_ne_last ((anchorBand k i.castSucc 3).mp e))
  · intro j hne hj
    exact hne (Fin.castSucc_injective _ ((anchorBand _ _ _).mp ((G.wOnPut j hz).mp hj)).symm)

theorem notri : ∀ x ∈ G.w 0, x ∈ G.w 1 → x ∉ G.w 2 := by
  intro x h0 h1 h2
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h0
  have he := bandE k _ hz
  exact noTriVec hz ((G.wOnPut 1 he).mp h1) ((G.wOnPut 2 he).mp h2)

end Grid
end GCfive

namespace GCfive.Grid

open scoped Classical
variable {k : ℕ} (G : Grid k)

def pull (w : ℕ → ℝ) (v : Space k) : ℝ :=
  if v ∈ unionE k then w (G.put 2 v) else 0

theorem pull_off (w : ℕ → ℝ) (z : Space k) (hz : z ∉ unionE k) : G.pull w z = 0 :=
  ite_eq_right hz

private theorem pull_eq (w : ℕ → ℝ) {v : Space k} (hv : v ∈ plane k 3)
    {z : Space k} (hz : ∃ x ∈ baseSet k, ∃ y ∈ baseSet k, z = x-y) :
    GQ1.extW G.ee w ((G.put 1 v:ℤ) + (G.K + G.e z)) = G.pull w (v+z) := by
  rw [GQ1.extW,pull,G.put_eq (by decide) (baseP hv), Nat.cast_one,one_mul]
  by_cases h : v+z ∈ unionE k
  · have he : (G.K:ℤ) + G.e v + (G.K + G.e z) = (G.put 2 (v+z):ℤ) := by
      rw [G.put_eq (by decide) (baseE h), map_add]
      push_cast
      ring
    have hx : G.put 2 (v+z) ∈ G.ee := Finset.mem_image_of_mem _ h
    rw [ite_eq_left ⟨_,hx,he⟩,he,Int.toNat_natCast,ite_eq_left h]
  · rw [ite_eq_right h]
    apply ite_eq_right
    rintro ⟨t,ht,he⟩
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [G.put_eq (by decide) (baseE hu),map_sub] at he
    push_cast at he
    have hs := G.esum (baseP hv) hx (baseE hu) hy (by omega)
    apply h
    rw [← add_sub_assoc,hs,add_sub_cancel_right]
    exact hu

theorem pull_corr {w : ℕ → ℝ} (hw : balanced G.p G.q G.ee G.nn w) :
    corrSym (G.pull w) := by
  intro z
  by_cases hz : ∃ x ∈ baseSet k, ∃ y ∈ baseSet k, z=x-y
  · have hn : ∃ x ∈ baseSet k, ∃ y ∈ baseSet k, -z=x-y := by
      obtain ⟨x,hx,y,hy,he⟩ := hz
      exact ⟨y,hy,x,hx,by rw [he,neg_sub]⟩
    have hs := (G.gb w).mp hw (G.K+G.e z)
    have hj : Set.InjOn (G.put 1) (↑(plane k 3)) :=
      fun _ hx _ hy => G.pinj (by decide) (baseP hx) (baseP hy)
    have hr : ((↑(2 * G.K : ℕ) : ℤ) - (G.K+G.e z)) = G.K+G.e (-z) := by
      rw [map_neg]
      omega
    rw [p,Finset.sum_image hj,Finset.sum_image hj,hr] at hs
    refine Eq.trans (Finset.sum_congr rfl fun v hv => (G.pull_eq w hv hz).symm) (hs.trans ?_)
    exact Finset.sum_congr rfl fun v hv => by rw [G.pull_eq w hv hn,sub_eq_add_neg]
  · apply Finset.sum_congr rfl
    intro v hv
    have ha : v+z ∉ unionE k :=
      fun h => hz ⟨_,baseE h,_,baseP hv,by abel⟩
    have hb : v-z ∉ unionE k :=
      fun h => hz ⟨_,baseP hv,_,baseE h,by abel⟩
    rw [G.pull_off w _ ha,G.pull_off w _ hb]

end GCfive.Grid

namespace GCfive.Grid
variable {k : ℕ} (G : Grid k)

theorem wCenter (i : Fin 3) (t : ℤ) (ht : (t,-unitQ i.castSucc) ∈ feet) :
    G.put 2 (t,0,0) ∈ G.w i := Finset.mem_image_of_mem _ (wcPoint k i t ht)

theorem dCenter (t : ℤ) (ht : t = 8 ∨ t = 16) : G.d (G.put 2 (t,0,0)) = 2 := by
  have hx : (t,0,0) ∈ pos k 3 ∩ negs k 3 := by
    rw [dCenters]
    rcases ht with rfl|rfl <;> simp
  have hp : G.put 2 (t,0,0) ∈ G.dp := Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).1
  have hn : G.put 2 (t,0,0) ∈ G.dn := Finset.mem_image_of_mem _ (Finset.mem_inter.mp hx).2
  norm_num [d,one,hp,hn]

theorem alpha : ∃ x ∈ G.w 0, x ∈ G.w 1 ∧ G.d x = 2 :=
  ⟨G.put 2 (8,0,0),G.wCenter 0 8 (by decide +kernel),G.wCenter 1 8 (by decide +kernel),
    G.dCenter 8 (.inl rfl)⟩

theorem beta : ∃ x ∈ G.w 0, x ∈ G.w 2 ∧ G.d x = 2 :=
  ⟨G.put 2 (16,0,0),G.wCenter 0 16 (by decide +kernel),G.wCenter 2 16 (by decide +kernel),
    G.dCenter 16 (.inr rfl)⟩

theorem meet12 : ∃ x ∈ G.w 1, x ∈ G.w 2 :=
  ⟨G.put 2 (32,0,0),G.wCenter 1 32 (by decide +kernel),G.wCenter 2 32 (by decide +kernel)⟩

end GCfive.Grid

namespace GCfive

theorem extOne {E W : Finset ℕ} (hw : W ⊆ E) (z : ℤ) :
    GQ1.extW E (one W) z = zInd W z := by
  rw [GQ1.extW, ← oneZExtension hw]
  refine if_congr ?_ rfl rfl
  rw [Finset.mem_image]
  exact exists_congr fun x => and_congr_right fun _ => eq_comm

theorem zInd_sum (P : Finset ℕ) (z : ℤ) :
    zInd P z = ∑ x ∈ P, if z = (x:ℤ) then (1:ℝ) else 0 := by
  rw [← extOne (Finset.Subset.refl _), GQ1.extWsum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [one, ite_eq_left hx]

theorem indSwap (P : Finset ℕ) (d : ℤ) :
    (∑ p ∈ P, zInd P ((p:ℤ)+d)) = ∑ p ∈ P, zInd P ((p:ℤ)-d) := by
  simp only [zInd_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p _ => ?_
  exact if_congr (by omega) rfl rfl

theorem symPair (P : Finset ℕ) (K : ℕ) (q : ℤ) :
    GQ1.Sym P (2*K) (fun z => zInd P (z-K-q) + zInd P (z-K+q)) := by
  intro d
  simp only [Nat.cast_mul, Nat.cast_ofNat, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  · convert indSwap P (d-K+q) using 1 <;>
      exact Finset.sum_congr rfl fun p _ => congrArg (zInd P) (by omega)
  · convert indSwap P (d-K-q) using 1 <;>
      exact Finset.sum_congr rfl fun p _ => congrArg (zInd P) (by omega)

end GCfive

namespace GCfive.Grid
variable {k : ℕ} (G : Grid k)

theorem dExt (z : ℤ) :
    GQ1.extW G.ee G.d z =
      zInd G.p (z-G.K-G.e (ray k 3)) + zInd G.p (z-G.K+G.e (ray k 3)) := by
  have shift {F : Finset ℕ} {s : ℤ} (h : (zList G.p).image (fun x => x+s) = zList F) :
      zInd G.p (z-s) = zInd F z := by
    rw [zInd_apply,zInd_apply]
    refine if_congr ?_ rfl rfl
    change z-s ∈ zList G.p ↔ z ∈ zList F
    rw [← h,Finset.mem_image]
    exact ⟨fun h' => ⟨_,h',sub_add_cancel _ _⟩, by rintro ⟨x,hx,rfl⟩; simpa using hx⟩
  rw [show z-G.K-G.e (ray k 3) = z-(G.K+G.e (ray k 3)) by abel,
    show z-G.K+G.e (ray k 3) = z-(G.K-G.e (ray k 3)) by abel,
    shift G.pairPlus,shift G.pairMinus,← extOne G.dpsub,← extOne G.dnsub]
  unfold GQ1.extW d
  split
  · rfl
  exact (add_zero _).symm

theorem dbal : balanced G.p G.q G.ee G.nn G.d := by
  rw [G.gb]
  rw [show GQ1.extW G.ee G.d = fun z =>
    zInd G.p (z-G.K-G.e (ray k 3)) + zInd G.p (z-G.K+G.e (ray k 3)) from funext G.dExt]
  exact symPair G.p G.K (G.e (ray k 3))

end GCfive.Grid

namespace GCfive

variable {k : ℕ}

private def oppDigits (a : Digit k) : Digit k := fun j => (a j).rev

private theorem opp_invol (a : Digit k) : oppDigits (oppDigits a) = a := by
  funext j
  exact Fin.rev_rev _

private theorem opp_weight (a : Digit k) : tableWeight (oppDigits a) = tableWeight a := by
  unfold tableWeight
  refine Finset.prod_congr rfl fun j _ => if_congr ?_ rfl rfl
  exact (by decide : ∀ b : Fin 3, b.rev.val = 1 ↔ b.val = 1) (a j)

private theorem opp_value (R : ℕ) (i : Fin 3) (a : Digit k) :
    digitVal R i (oppDigits a) = -digitVal R i a := by
  unfold digitVal
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ((oppDigits a j).val:ℤ)-1 = -(((a j).val:ℤ)-1) :=
    (by decide : ∀ b : Fin 3, (b.rev.val:ℤ)-1 = -((b.val:ℤ)-1)) (a j)
  rw [hn, neg_mul, neg_mul]

private theorem shiftPairSum (P : Finset ℕ) (K : ℕ) (q u d : ℤ) :
    (∑ p ∈ P, (zInd P ((p:ℤ)+d-K-u-q) + zInd P ((p:ℤ)+d-K-u+q))) =
      ∑ p ∈ P, (zInd P ((p:ℤ)+(((2*K:ℕ):ℤ)-d)-K-(-u)-q) +
        zInd P ((p:ℤ)+(((2*K:ℕ):ℤ)-d)-K-(-u)+q)) := by
  have h₁ (p : ℕ) : (p:ℤ)+d-K-u = p+(d-u)-K := by omega
  have h₂ (p : ℕ) : (p:ℤ)+(((2*K:ℕ):ℤ)-d)-K-(-u) = p+(((2*K:ℕ):ℤ)-(d-u))-K := by omega
  simp only [h₁,h₂]
  exact symPair P K q (d-u)

namespace Grid
variable (G : Grid k)

theorem wbal (i : Fin 3) : balanced G.p G.q G.ee G.nn (one (G.w i)) := by
  rw [G.gb]
  intro d
  simp only [extOne (G.wsub i), G.tableH]
  let q := (G.R:ℤ)^(3*k+i.val)
  let f (d : ℤ) (p : ℕ) (a : Digit k) := tableWeight a *
      (zInd G.p ((p:ℤ)+d-G.K-digitVal G.R i a-q) + zInd G.p ((p:ℤ)+d-G.K-digitVal G.R i a+q))
  change (∑ p ∈ G.p, ∑ a : Digit k, f d p a) =
    ∑ p ∈ G.p, ∑ a : Digit k, f (((2*G.K:ℕ):ℤ)-d) p a
  rw [Finset.sum_comm, Finset.sum_comm (s := G.p)]
  refine Finset.sum_bij' (fun a _ => oppDigits a) (fun a _ => oppDigits a)
    (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
    (fun a _ => opp_invol a) (fun a _ => opp_invol a) ?_
  intro a _
  simp only [f, opp_weight, opp_value, ← Finset.mul_sum]
  exact congrArg (tableWeight a * ·) (shiftPairSum G.p G.K q (digitVal G.R i a) d)

end Grid
end GCfive

namespace GCfive.Grid

variable {k : ℕ} (G : Grid k)

theorem pullD : G.pull G.d = dv k := by
  funext v
  by_cases hv : v ∈ unionE k
  · rw [pull,ite_eq_left hv, G.dOnPut hv]
  · have hp : v ∉ pos k 3 := fun h => hv (posE k 3 h)
    have hn : v ∉ negs k 3 := fun h => hv (negE k 3 h)
    simp [G.pull_off G.d v hv,dv,wExt,hp,hn]

theorem pullW (i : Fin 3) :
    G.pull (one (G.w i)) = wExt (band k i.castSucc) := by
  funext v
  by_cases hv : v ∈ unionE k
  · rw [pull,ite_eq_left hv, w, G.onPut (bandE k i.castSucc) hv]
  · have hx : v ∉ band k i.castSucc := fun h => hv (bandE k _ h)
    rw [G.pull_off _ _ hv,wExt,ite_eq_right hx]

theorem gridSpan (u : ℕ → ℝ) (hu : balanced G.p G.q G.ee G.nn u) :
    ∃ (a : ℝ) (y : Fin 3 → ℝ), ∀ x ∈ G.ee,
    u x = a * G.d x + ∑ i, y i * one (G.w i) x := by
  have hd := G.pull_corr G.dbal
  rw [G.pullD] at hd
  have hw (i : Fin 3) : corrSym (wExt (band k i.castSucc)) := by
    rw [← G.pullW]
    exact G.pull_corr (G.wbal i)
  obtain ⟨a,y,h⟩ := spanVec (G.pull u) (G.pull_off u) (G.pull_corr hu) hd hw
  refine ⟨a,y,?_⟩
  intro v hv
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hv
  specialize h x
  have eqW (i : Fin 3) : wExt (band k i.castSucc) x = one (G.w i) (G.put 2 x) :=
    (G.onPut (bandE k i.castSucc) hx).symm
  simp only [pull,ite_eq_left hx,← G.dOnPut hx,eqW] at h
  exact h

theorem data :
    LPData G.p G.q G.ee G.b G.nn G.d G.w ((2:ℝ)^(3*k)) ((3:ℝ)^(3*k)) :=
  ⟨by positivity,by positivity,G.gridSpan,G.dbal,G.dbox,fun i => oneLegal (G.wsub i) (G.wbal i),
    G.dscore,G.wscore,G.danchor,G.wanchor,G.alpha,G.beta,G.meet12,G.notri⟩

end GCfive.Grid

theorem Conjectures.TriangleLogSaving.Gc05 : (open scoped Classical in
∀ k : ℕ, 0 < k → ∃ n : ℕ, ∃ P Q E B : Finset ℕ, P ∪ Q ∪ E ⊆ Finset.Icc 0 n ∧
 P.Nonempty ∧ Disjoint P Q ∧ Disjoint (P ∪ Q) E ∧ (∃ s : ℤ, s ≠ 0 ∧ ∀ z : ℤ, (∃ p ∈ P, z = (p:ℤ)+s) ↔ ∃ q ∈ Q, z = (q:ℤ)) ∧
let M := fun (d x : ℕ) =>
   ((P.filter fun p => Nat.dist p x = d).card:ℝ) -
   ((Q.filter fun q => Nat.dist q x = d).card:ℝ)
let J := Finset.Icc 1 n
let opt := fun (E : Finset ℕ) (f t i : ℝ) =>
  let valid := fun w : ℕ → ℝ =>
    (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
  let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
  let family := E.powerset.filter fun W => W.Nonempty ∧ legal W
  let pack := fun t : Finset ℕ → ℝ =>
    (∀ W ∈ family, 0 ≤ t W) ∧
    (∀ x ∈ E, (∑ W ∈ family, if x ∈ W then t W else 0) ≤ 1)
  let value := fun t : Finset ℕ → ℝ => ∑ W ∈ family, t W * ((W ∩ B).card:ℝ)
  let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
  (∃ w, valid w ∧ val w = f) ∧ (∀ w, valid w → val w ≤ f) ∧
  (∃ z, pack z ∧ value z = t) ∧ (∀ z, pack z → value z ≤ t) ∧
  (∃ W, legal W ∧ ((W ∩ B).card:ℝ) = i) ∧ (∀ W, legal W → ((W ∩ B).card:ℝ) ≤ i)
let valid := fun w : ℕ → ℝ =>
  (∀ x ∈ E, 0 ≤ w x ∧ w x ≤ 1) ∧ (∀ d ∈ J, ∑ x ∈ E, M d x * w x = 0)
let val := fun w : ℕ → ℝ => ∑ x ∈ E ∩ B, w x
let legal := fun W : Finset ℕ => W ⊆ E ∧ ∀ d ∈ J, ∑ x ∈ W, M d x = 0
let one := fun (W : Finset ℕ) (x : ℕ) => if x ∈ W then (1:ℝ) else 0
let cv := fun (C : Finset ℤ) (f g : ℤ → ℝ) (z : ℤ) => ∑ j ∈ C, f j * g (z-j)
let ind := fun (A : Finset ℤ) (z : ℤ) => if z ∈ A then (1:ℝ) else 0
let Pz := P.image (fun x => (x:ℤ))
let Ez := E.image (fun x => (x:ℤ))
let ext := fun (w : ℕ → ℝ) (z : ℤ) => if z ∈ Ez then w z.toNat else 0
let rep := fun (w : ℕ → ℝ) (C : Finset ℤ) (f : ℤ → ℝ) =>
 ∀ z : ℤ, ext w z = cv C f (ind Pz) z
let tr := fun j : ℤ => ∀ p ∈ Pz, p+j ∈ Ez
let pair := fun w : ℕ → ℝ =>
 ∃ j k : ℤ, j ≠ k ∧ tr j ∧ tr k ∧ (∀ l : ℤ, tr l → l = j ∨ l = k) ∧
   ((Pz.image (fun x => x+j)) ∩ (Pz.image (fun x => x+k))).card = 2 ∧
   ∀ z : ℤ, 2 * ext w z = ind Pz (z-j) + ind Pz (z-k)
let fam := E.powerset.filter fun W => W.Nonempty ∧ legal W
let cost := fun (S : Fin 4 → Finset ℕ) (b : ℕ) =>
 ∃ g : Fin 4 → (ℤ →₀ ℝ), (∃ i, g i ≠ 0) ∧ (∑ i, (g i).support.card) ≤ b ∧
   ∀ z : ℤ, (∑ i : Fin 4, ∑ x ∈ S i, (g i) (z-(x:ℤ))) = 0
let tables := fun (S : Fin 4 → Finset ℕ) =>
 S 3 = P ∧ S 0 ∈ fam ∧ S 1 ∈ fam ∧ S 2 ∈ fam ∧ S 0 ≠ S 1 ∧ S 1 ≠ S 2 ∧ S 0 ≠ S 2
let r : ℝ := P.card
∃ f t i : ℝ, opt E f t i ∧ r ≤ 50*(f-t) ∧ r ≤ 50*(t-i) ∧ 2*t = 3*i ∧
(∃ w, valid w ∧ val w = f ∧ pair w ∧
   ∀ u, valid u → val u = f → ∀ x ∈ E, u x = w x) ∧
 fam.card = 3 ∧ (∀ W ∈ fam, ∃ C a, rep (one W) C a) ∧
 ∃ S, tables S ∧ ∀ b : ℕ, cost S b ↔ 3*2^k ≤ b) := by
  intro k hk
  obtain ⟨G⟩ := GCfive.existsGrid k
  have h := G.data
  refine ⟨G.nn,G.p,G.q,G.ee,G.b,G.subsetAll,G.pne,G.pqDis,G.eDis,G.shiftQ,?_⟩
  dsimp only
  exact ⟨_,_,_,h.optimal,G.finalNum.1,G.finalNum.2.1,G.finalNum.2.2,
    ⟨_,h.best.1,h.best.2,G.pair hk,h.unique⟩,G.tableTail G.pne h⟩
