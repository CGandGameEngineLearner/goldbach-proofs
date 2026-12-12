import Erdos963Fourteen
import IntegerBinaryFibers

/-!
# Different totals of affinely dissociated five-subsets

Any nine distinct integers contain two affinely dissociated five-subsets whose
unrestricted total sums differ. A primitive binary split reduces the problem
to mixed parity. The larger fiber supplies four affinely dissociated points.
If the other fiber is a singleton, use eight-point extraction in the larger fiber.
-/

namespace Erdos963.OrderedAffine

private theorem restrict_affine {m n : ℕ} {v : Fin n → ℤ} (hv : IntegerAffinelyDissociated v)
    (e : Fin m ↪ Fin n) : IntegerAffinelyDissociated (v ∘ e) := by
  intro A B hcard hsum
  apply Finset.map_injective e
  apply hv _ _ (by simpa using hcard)
  simpa [Function.comp_def] using hsum

private theorem ordered_four {a b c d : ℤ} (hab : a<b) (hbc : b<c) (hcd : c<d)
    (hn : a+d ≠ b+c) : IntegerAffinelyDissociated ![a,b,c,d] := by
  let e := 2*d-a+1
  let v : Fin 5 → ℤ := ![a,b,c,d,e]
  have h5 : IntegerAffinelyDissociated v := by
    apply (int_affine_iff_cast _).mpr
    apply affine_five_of_no_collision
    · change (a:ℝ)<b
      exact_mod_cast hab
    · change (b:ℝ)<c
      exact_mod_cast hbc
    · change (c:ℝ)<d
      exact_mod_cast hcd
    · change (d:ℝ)<(e:ℝ)
      exact_mod_cast (show d<e by dsimp [e]; omega)
    · change ¬((a:ℝ)+d=b+c ∨ (a:ℝ)+e=b+c ∨ (a:ℝ)+e=b+d ∨ (a:ℝ)+e=c+d ∨ (b:ℝ)+e=c+d)
      push Not
      have h1 : (a:ℝ)+d ≠ b+c := by exact_mod_cast hn
      have he : (e:ℝ)=2*d-a+1 := by dsimp [e]; push_cast; ring
      have hA : (a:ℝ)<b := by exact_mod_cast hab
      have hB : (b:ℝ)<c := by exact_mod_cast hbc
      have hC : (c:ℝ)<d := by exact_mod_cast hcd
      exact ⟨h1,by linarith,by linarith,by linarith,by linarith⟩
  convert restrict_affine h5 (Fin.castSuccEmb : Fin 4 ↪ Fin 5) using 1
  funext i
  fin_cases i <;> rfl

private theorem four_of_five (S : Finset ℤ) (hS : 5≤S.card) : HasAffineTuple 4 S := by
  obtain ⟨T,hT,hfive⟩ := Finset.exists_subset_card_eq hS
  let z := T.orderEmbOfFin hfive
  have hz : StrictMono z := z.strictMono
  have pick (i : Fin 5) (hi : 2 < i) (hne : z 0+z i ≠ z 1+z 2) : HasAffineTuple 4 S := by
    refine ⟨![z 0,z 1,z 2,z i],?_,ordered_four (hz (by decide : (0:Fin 5)<1))
      (hz (by decide : (1:Fin 5)<2)) (hz hi) hne⟩
    intro j
    fin_cases j <;> exact hT (T.orderEmbOfFin_mem hfive _)
  by_cases h : z 0+z 3 = z 1+z 2
  · exact pick 4 (by decide) (by have q := hz (by decide : (3:Fin 5)<4); omega)
  · exact pick 3 (by decide) h

def TwoFiveTotals (S : Finset ℤ) : Prop :=
  ∃ v w : Fin 5 → ℤ, (∀ i, v i ∈ S) ∧ (∀ i, w i ∈ S) ∧
    IntegerAffinelyDissociated v ∧ IntegerAffinelyDissociated w ∧ (∑ i,v i) ≠ ∑ i,w i

private theorem append_mem {n : ℕ} {S : Finset ℤ} {v : Fin n → ℤ} (h : ∀ i,v i∈S)
    {z : ℤ} (hz : z∈S) (i : Fin (n+1)) : appendPoint v z i∈S := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.lastCases z v (Fin.last n)∈S
    rw [Fin.lastCases_last]
    exact hz
  · simpa only [appendPoint,Fin.lastCases_castSucc] using h j

private theorem sum_append {n : ℕ} (v : Fin n → ℤ) (z : ℤ) :
    (∑ i,appendPoint v z i) = (∑ i,v i)+z := by
  rw [Fin.sum_univ_castSucc]
  simp only [appendPoint,Fin.lastCases_last,Fin.lastCases_castSucc]

private theorem sum_congruent {n : ℕ} {a : ℤ} (v : Fin n → ℤ) (hc : ∀ i,(v i-a)%2=0) :
    2 ∣ (∑ i,v i)-(n:ℤ)*a := by
  have h : 2 ∣ (∑ i,(v i-a)) := Finset.dvd_sum (fun i _ => Int.dvd_iff_emod_eq_zero.mpr (hc i))
  simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] using h

private theorem two_five_from_parts {S A B : Finset ℤ} (hA : A⊆S) (hB : B⊆S)
    (a : ℤ) (parA : ∀ x∈A,(x-a)%2=0) (parB : ∀ x∈B,(x-a)%2=1)
    (hbig : 5≤A.card) (hother : B.Nonempty) (htot : A.card+B.card=9) : TwoFiveTotals S := by
  obtain ⟨v,hv,hadv⟩ := four_of_five A hbig
  have happ (z : ℤ) (hz : z∈B) : IntegerAffinelyDissociated (appendPoint v z) :=
    append_opposite_parity hadv a z (fun i => parA _ (hv i)) (parB z hz)
  have mem (z : ℤ) (hz : z∈B) := append_mem (fun i => hA (hv i)) (hB hz)
  by_cases htwo : 1<B.card
  · obtain ⟨y,hy,z,hz,hne⟩ := Finset.one_lt_card.mp htwo
    exact ⟨_,_,mem y hy,mem z hz,happ y hy,happ z hz,by simpa [sum_append] using hne⟩
  · obtain ⟨y,hy⟩ := hother
    have hp : 0<B.card := Finset.card_pos.mpr ⟨y,hy⟩
    obtain ⟨w,_,hw,hadw⟩ := eight_integers_extract_five A (by omega)
    refine ⟨w,appendPoint v y,fun i => hA (hw i),mem y hy,hadw,happ y hy,?_⟩
    intro eq
    rw [sum_append] at eq
    obtain ⟨k,hk⟩ := sum_congruent v (fun i => parA _ (hv i))
    obtain ⟨l,hl⟩ := sum_congruent w (fun i => parA _ (hw i))
    have hh := parB y hy
    norm_num at hk hl
    omega

theorem nine_two_five_mixed (S : Finset ℤ) (hS : S.card=9)
    (he : ∃x∈S, x%2=0) (ho : ∃x∈S, x%2=1) : TwoFiveTotals S := by
  let A := S.filter (fun x => x%2=0)
  let B := S.filter (fun x => x%2=1)
  have mA (x : ℤ) (h : x∈A) : x%2=0 := (Finset.mem_filter.mp h).2
  have mB (x : ℤ) (h : x∈B) : x%2=1 := (Finset.mem_filter.mp h).2
  have nonA : A.Nonempty := by obtain ⟨x,hx,hr⟩ := he; exact ⟨x,Finset.mem_filter.mpr ⟨hx,hr⟩⟩
  have nonB : B.Nonempty := by obtain ⟨x,hx,hr⟩ := ho; exact ⟨x,Finset.mem_filter.mpr ⟨hx,hr⟩⟩
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have v := mA x hx
    have w := mB x hy
    omega
  have hp : A∪B=S := by
    ext y
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · rintro (⟨mm,_⟩|⟨mm,_⟩) <;> exact mm
    · intro mm
      have h : y%2=0 ∨ y%2=1 := by omega
      exact h.elim (fun h => Or.inl ⟨mm,h⟩) (fun h => Or.inr ⟨mm,h⟩)
  have total : A.card+B.card=9 := by rw [← Finset.card_union_of_disjoint hdis,hp,hS]
  by_cases h : 5≤A.card
  · exact two_five_from_parts (A:=A) (B:=B) (Finset.filter_subset _ _) (Finset.filter_subset _ _) 0
      (fun x hx => by simpa using mA x hx) (fun x hx => by simpa using mB x hx) h nonB total
  · exact two_five_from_parts (A:=B) (B:=A) (Finset.filter_subset _ _) (Finset.filter_subset _ _) 1
      (fun x hx => by have hh := mB x hx; omega) (fun x hx => by have hh := mA x hx; omega)
      (by omega) nonA (by omega)

end Erdos963.OrderedAffine

namespace Erdos963.OrderedAffine

private theorem normalize_nine (S : Finset ℤ) (hS : S.card=9) : TwoFiveTotals S := by
  obtain ⟨X,Y,a,g,cover,_,nonX,nonY,_,hg,hX,hY⟩ :=
    Erdos963.IntegerSplit.exists_binary_fibers (by omega : 2≤S.card)
  let f (x : ℤ) := (x-a)/g
  have even (x : ℤ) (hx : x∈X) : a+g*f x=x ∧ f x%2=0 := by
    obtain ⟨k,hk⟩ := hX x hx
    have form : x-a=(2*k)*g := by linear_combination hk
    have fx : f x=2*k := by simp [f,form,hg]
    rw [fx]
    constructor
    · linear_combination -form
    · omega
  have odd (x : ℤ) (hx : x∈Y) : a+g*f x=x ∧ f x%2=1 := by
    obtain ⟨k,hk⟩ := hY x hx
    have form : x-a=(2*k+1)*g := by linear_combination hk
    have fx : f x=2*k+1 := by simp [f,form,hg]
    rw [fx]
    constructor
    · linear_combination -form
    · omega
  have recov (x : ℤ) (hx : x∈S) : a+g*f x=x := by
    rw [←cover] at hx
    exact (Finset.mem_union.mp hx).elim (fun h => (even x h).1) (fun h => (odd x h).1)
  have hi : Set.InjOn f (↑S : Set ℤ) := by
    intro x hx y hy eq
    rw [←recov x hx,←recov y hy,eq]
  let T := S.image f
  have hcard : T.card=9 := (Finset.card_image_of_injOn hi).trans hS
  obtain ⟨x,hx⟩ := nonX
  obtain ⟨y,hy⟩ := nonY
  have hxS : x∈S := cover ▸ Finset.mem_union_left Y hx
  have hyS : y∈S := cover ▸ Finset.mem_union_right X hy
  obtain ⟨v,w,hv,hw,hdv,hdw,hne⟩ := nine_two_five_mixed T hcard
    ⟨f x,Finset.mem_image_of_mem _ hxS,(even x hx).2⟩
    ⟨f y,Finset.mem_image_of_mem _ hyS,(odd y hy).2⟩
  have back (z : ℤ) (hz : z∈T) : a+g*z∈S := by
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    rw [recov j hj]
    exact hj
  have sum_lift (v : Fin 5 → ℤ) :
      (∑ i, (a+g*v i))=5*a+g*(∑ i,v i) := by
    simp [Finset.sum_add_distrib,Finset.mul_sum]
  refine ⟨fun i=>a+g*v i,fun i=>a+g*w i,fun i => back _ (hv i),fun i => back _ (hw i),
    affine_rescale hdv a g hg,affine_rescale hdw a g hg,?_⟩
  intro eq
  change (∑ i,(a+g*v i))=(∑ i,(a+g*w i)) at eq
  rw [sum_lift,sum_lift] at eq
  exact hne (mul_left_cancel₀ hg (add_left_cancel eq))

private theorem set_with_total {S : Finset ℤ} {v : Fin 5 → ℤ} (hm : ∀ i,v i∈S)
    (hv : IntegerAffinelyDissociated v) :
    ∃ D ⊆ S, D.card=5 ∧ IntegerAffineSet D ∧ (∑ x ∈ D,x)=∑ i,v i := by
  have inj : Function.Injective v := by
    intro i j h
    have same := hv {i} {j} (by simp) (by simpa using h)
    simpa using same
  let e : Fin 5 ↪ ℤ := ⟨v,inj⟩
  let D := Finset.univ.map e
  have card : D.card=5 := by simp [D]
  have hd (i : Fin 5) : v i∈D := Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  obtain ⟨E,hsub,he,ha⟩ := actual_set_of_tuple (show HasAffineTuple 5 D from ⟨v,hd,hv⟩)
  have eqED := Finset.eq_of_subset_of_card_le hsub (show D.card≤E.card by omega)
  refine ⟨D,?_,card,eqED ▸ ha,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hx
    exact hm i
  · simp [D,e]

/-- Every integer set of size at least nine contains two affinely dissociated
five-element subsets having different total sums. -/
theorem nine_affine_five_different_totals (S : Finset ℤ) (hS : 9≤S.card) :
    ∃ A ⊆ S, ∃ B ⊆ S, A.card=5 ∧ B.card=5 ∧ IntegerAffineSet A ∧ IntegerAffineSet B ∧
      (∑ x ∈ A,x) ≠ ∑ x ∈ B,x := by
  obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨v,w,hv,hw,ha,hb,hn⟩ := normalize_nine T hcard
  obtain ⟨A,hA,hAcard,hAaff,hAtot⟩ := set_with_total (fun i => hT (hv i)) ha
  obtain ⟨B,hB,hBcard,hBaff,hBtot⟩ := set_with_total (fun i => hT (hw i)) hb
  exact ⟨A,hA,B,hB,hAcard,hBcard,hAaff,hBaff,by rwa [hAtot,hBtot]⟩


end Erdos963.OrderedAffine

#print axioms Erdos963.OrderedAffine.nine_affine_five_different_totals
