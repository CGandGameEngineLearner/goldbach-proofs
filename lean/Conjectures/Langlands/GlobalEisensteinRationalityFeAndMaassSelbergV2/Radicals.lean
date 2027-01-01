import Conjectures.Langlands.GlobalEisensteinRationalityFeAndMaassSelbergV2.Blocks

namespace GlobalSeries
open Matrix AdelicHN
open scoped Matrix
noncomputable section
variable {A F : Type} [CommRing A] [CommRing F] {m : ℕ}

def side (s : Bool) (x y : H m A) : Big m A := if s then pair y x else pair x y

lemma side_mul (s : Bool) (x y a b : H m A) :
    side s x y * side s a b = side s (x*a) (y*b) := by
  cases s <;> exact pair_mul .. 

def put (s : Bool) : H m A →* Big m A where
  toFun x := side s x 1
  map_one' := by cases s <;> exact pair_one
  map_mul' x y := by rw [side_mul,one_mul]

lemma put_left (s : Bool) (x a b : H m A) :
    put s x * side s a b = side s (x*a) b := by
  change side s x 1 * _ = _
  rw [side_mul,one_mul]

lemma put_right (s : Bool) (x a b : H m A) :
    side s a b * put s x = side s (a*x) b := by
  change _ * side s x 1 = _
  rw [side_mul,mul_one]

lemma put_mem (s : Bool) (x : H m A) : put s x ∈ Levi m A := by
  cases s
  · exact pair_mem x 1
  · exact pair_mem 1 x

def rationals (φ : F →+* A) (n : ℕ) : Subgroup (H n A) :=
  (GeneralLinearGroup.map φ).range

lemma pair_rat {φ : F →+* A} {a b : H m A} (ha : a ∈ rationals φ m)
    (hb : b ∈ rationals φ m) : pair a b ∈ rationals φ (m+m) := by
  obtain ⟨x,rfl⟩ := ha
  obtain ⟨y,rfl⟩ := hb
  exact ⟨pair x y, map_pair _ _ _⟩

lemma put_rat {φ : F →+* A} {x : H m A} (s : Bool) (hx : x ∈ rationals φ m) :
    put s x ∈ rationals φ (m+m) := by
  cases s
  · exact pair_rat hx (Subgroup.one_mem _)
  · exact pair_rat (Subgroup.one_mem _) hx

def smallRad (A : Type) [CommRing A] (m r : ℕ) (s : Bool) : Subgroup (Big m A) :=
  let l : ℕ := if s then m else 0
  Subgroup.closure {u | (∀ i : Fin (m+m), u.val i i = 1) ∧
     ∀ i j : Fin (m+m), i ≠ j →
      ¬ (l ≤ i.val ∧ i.val < l + r ∧ l + r ≤ j.val ∧ j.val < l + m) → u.val i j = 0}

lemma split_unit {a b : Mat m A} {x : Big m A} (he : x.val = block a 0 0 b) :
    IsUnit a.det ∧ IsUnit b.det := by
  have hu : IsUnit x.val.det := (GeneralLinearGroup.det x).isUnit
  rwa [he,det_block,IsUnit.mul_iff] at hu

set_option maxHeartbeats 900000 in
theorem smallRad_map (m r : ℕ) (s : Bool) (hr : r < m) :
    smallRad A m r s = (radical A m r).map (put s) := by
  apply le_antisymm
  · unfold smallRad
    dsimp only
    rw [Subgroup.closure_le]
    intro g hg
    rcases hg with ⟨hd,hz⟩
    let a := Matrix.of (fun i j : Fin m => g.val (lo i) (lo j))
    let b := Matrix.of (fun i j : Fin m => g.val (hi i) (hi j))
    have he : g.val = block a 0 0 b := by
      ext i j
      rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · rw [bll]; rfl
      · rw [blh,Matrix.zero_apply]
        apply hz <;> cases s <;> simp only [lo,hi,Fin.val_castAdd,Fin.val_natAdd,
          Bool.false_eq_true,ite_false,ite_true,ne_eq,Fin.ext_iff] <;> omega
      · rw [bhl,Matrix.zero_apply]
        apply hz <;> cases s <;> simp only [lo,hi,Fin.val_castAdd,Fin.val_natAdd,
          Bool.false_eq_true,ite_false,ite_true,ne_eq,Fin.ext_iff] <;> omega
      · rw [bhh]; rfl
    have hu := split_unit he
    cases s
    · have hb : b = 1 := by
        ext i j
        rw [Matrix.one_apply]
        split
        · subst j; exact hd _
        · exact hz _ _ (fun e => by simp [hi] at e; contradiction)
            (by simp only [hi,Fin.val_natAdd,Bool.false_eq_true,ite_false]; omega)
      refine ⟨GeneralLinearGroup.mk'' a hu.1,Subgroup.subset_closure ⟨fun i => hd _,?_⟩,
        Units.ext (show block a 0 0 1 = g.val by rw [he,hb])⟩
      intro i j hn hp
      exact hz _ _ (fun e => by simp [lo] at e; contradiction) (by
        simp only [lo,Fin.val_castAdd,Bool.false_eq_true,ite_false]; omega)
    · have ha : a = 1 := by
        ext i j
        rw [Matrix.one_apply]
        split
        · subst j; exact hd _
        · exact hz _ _ (fun e => by simp [lo] at e; contradiction)
            (by simp only [lo,Fin.val_castAdd,ite_true]; omega)
      refine ⟨GeneralLinearGroup.mk'' b hu.2,Subgroup.subset_closure ⟨fun i => hd _,?_⟩,
        Units.ext (show block 1 0 0 b = g.val by rw [he,ha])⟩
      intro i j hn hp
      exact hz _ _ (fun e => by simp [hi] at e; contradiction)
        (by simp only [hi,Fin.val_natAdd,ite_true]; omega)
  · rw [Subgroup.map_le_iff_le_comap]
    unfold radical
    rw [Subgroup.closure_le]
    intro x hx
    change put s x ∈ smallRad A m r s
    apply Subgroup.subset_closure
    constructor
    · intro i
      cases s
      · change block x.val 0 0 1 i i = 1
        rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩
        · rw [bll,hx.1]
        · rw [bhh,one_apply_eq]
      · change block 1 0 0 x.val i i = 1
        rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩
        · rw [bll,one_apply_eq]
        · rw [bhh,hx.1]
    · intro i j hn hp
      cases s
      · change block x.val 0 0 1 i j = 0
        rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
        · rw [bll]; apply hx.2 _ _ (fun e => hn (congrArg lo e))
          simp only [lo,Fin.val_castAdd,Bool.false_eq_true,ite_false] at hp
          omega
        · rw [blh]; rfl
        · rw [bhl]; rfl
        · rw [bhh,one_apply_ne (fun e => hn (congrArg hi e))]
      · change block 1 0 0 x.val i j = 0
        rcases cases_fin i with ⟨i,rfl⟩ | ⟨i,rfl⟩ <;> rcases cases_fin j with ⟨j,rfl⟩ | ⟨j,rfl⟩
        · rw [bll,one_apply_ne (fun e => hn (congrArg lo e))]
        · rw [blh]; rfl
        · rw [bhl]; rfl
        · rw [bhh]; apply hx.2 _ _ (fun e => hn (congrArg hi e))
          simp only [hi,Fin.val_natAdd,ite_true] at hp
          omega

lemma small_le (r : ℕ) (s : Bool) (hr : r < m) : smallRad A m r s ≤ Levi m A := by
  rw [smallRad_map m r s hr]
  rintro _ ⟨x,_,rfl⟩
  exact put_mem _ _

theorem level (O : Subring A) (K : Subgroup (Big m A))
    (hK : (K.subgroupOf (compactGroup O (m+m))).FiniteIndex) (s : Bool) :
    ∃ L : Subgroup (H m A), (L.subgroupOf (compactGroup O m)).FiniteIndex ∧
      ∀ x ∈ L, ∀ k ∈ compactGroup O (m+m), k⁻¹ * put s x * k ∈ K := by
  let C := compactGroup O m
  let D := compactGroup O (m+m)
  have lift (x : C) : put s x.val ∈ D := by
    have hx : x.val ∈ rationals O.subtype m := x.property
    exact put_rat s hx
  let ψ := ((put s).comp C.subtype).codRestrict D lift
  let U := (K.subgroupOf D).normalCore
  let V := U.comap ψ
  refine ⟨V.map C.subtype,?_,?_⟩
  · change ((V.map C.subtype).comap C.subtype).FiniteIndex
    rw [Subgroup.comap_map_eq_self_of_injective C.subtype_injective]
    exact inferInstanceAs (U.comap ψ).FiniteIndex
  · rintro _ ⟨x,hx,rfl⟩ k hk
    let y : D := ⟨k,hk⟩
    have he := (K.subgroupOf D).normalCore_le
      (Subgroup.Normal.conj_mem (ψ x) (show ψ x ∈ U from hx) y⁻¹)
    rw [inv_inv] at he
    exact he

lemma transfer {φ : F →+* A} {K : Subgroup (Big m A)} {L : Subgroup (H m A)}
    {s : Bool} {k : Big m A} (hk : ∀ z ∈ L, k⁻¹ * put s z * k ∈ K)
    {r : ℕ} (hr : r < m) {x : H m A}
    (hc : contracted (rationals φ m) L (radical A m r) x) (y : H m A) :
    contracted (Levi m A ⊓ rationals φ (m+m)) K (smallRad A m r s) (side s x y * k) := by
  rw [smallRad_map m r s hr]
  rintro ⟨_,u,hu,rfl⟩
  obtain ⟨a,ha,z,hz,e⟩ := hc ⟨u,hu⟩
  refine ⟨⟨put s a.val,⟨a.val,a.property,rfl⟩⟩,⟨put_mem _ _,put_rat _ ha⟩,_,hk z hz,?_⟩
  change put s u * (side s x y * k) = put s a.val * (side s x y * k) * (k⁻¹ * put s z * k)
  change u * x = a.val * x * z at e
  rw [← mul_assoc,put_left,e,← put_right,← put_left]
  group

end
end GlobalSeries
