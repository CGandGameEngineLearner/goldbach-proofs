import Conjectures.Goldbach.DswStepGammaProgression.GPDictionary
import Conjectures.Goldbach.DswStepGammaProgression.GPCharacters
-- Adapted from DswStepPerturbedSawinSum/Characters by @xiao-qiu-qiu 10423e4295.

/- RankDimension -/
section
section
open GammaDwork Finset GpFruit.Fiber GpFruit.Silent.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A J E : Type} [LinearOrder A] [Fintype A] [Fintype J]

def height (x : (Finset A × E) × (J →₀ ℕ)) := x.1.1.card + x.2.degree

/- Select the two gradings independently. The differential has
bidegree zero in total height and minus one in chain degree. -/
def face (p : ℕ) [Fact p.Prime] (A J : Type) (h l : ℕ) : CubeOp p A J J :=
  (Shell.layer p height h).comp (Shell.layer p (fun z => z.1.1.card) l)

lemma layer_basis (f : E × (J →₀ ℕ) → ℕ) (h : ℕ) (e : E) (m : J →₀ ℕ) :
    Shell.layer p f h (basis p e m) =
      if f (e,m) = h then basis p e m else 0 :=
  Shell.layer_point f h (e,m)

lemma face_basis (h l : ℕ) (s : Finset A) (e : A → J) (m : J →₀ ℕ) :
    face p A J h l (basis p (s,e) m) =
      if s.card = l ∧ s.card + m.degree = h then basis p (s,e) m else 0 := by
  rw [face,ContinuousLinearMap.comp_apply,layer_basis]
  by_cases hs : s.card = l
  · rw [ite_eq_left hs,layer_basis,height]
    simp only [hs,true_and]
  · rw [ite_eq_right hs,map_zero,ite_eq_right (fun hm => hs hm.1)]

lemma get_face (h l : ℕ) (s : Finset A) (x : Total p A J) :
    get s (face p A J h l x) = if s.card = l then
      Shell.layer p (fun z => s.card + z.2.degree) h (get s x) else 0 := by
  let S : Shell.Space p A J →L[ℂ_[p]] Shell.Space p A J :=
    if s.card = l then Shell.layer p (fun z => s.card + z.2.degree) h else 0
  have he : (get s).comp (face p A J h l) = S.comp (get s) := by
    apply ext_basis
    rintro ⟨t,e⟩ m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,face_basis,← put_basis]
    by_cases ht : s = t
    · subst t
      rw [get_put]
      by_cases hs : s.card = l
      · simp only [hs,true_and,S,ite_true,layer_basis]
        split <;> simp only [get_put,map_zero]
      · simp [S,hs]
    split <;> simp only [get_put_ne ht,map_zero]
  have he' : get s (face p A J h l x) = S (get s x) := DFunLike.congr_fun he x
  rw [he']
  by_cases hs : s.card = l <;> simp [S,hs]

lemma shift_layer (h : ℕ) {s : Finset A} {i : A} (hi : i ∉ s) (x : Shell.Space p A J) :
    Shell.insertOp p i (Shell.layer p (fun z => (insert i s).card + z.2.degree) h x) =
      Shell.layer p (fun z => s.card + z.2.degree) h (Shell.insertOp p i x) := by
  have he : (Shell.insertOp p i).comp
      (Shell.layer p (fun z => (insert i s).card + z.2.degree) h) =
        (Shell.layer p (fun z => s.card + z.2.degree) h).comp
          (Shell.insertOp p (J := J) i) := by
    apply ext_basis
    intro e m
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,layer_basis,
      Shell.insert_basis,map_sum,card_insert_of_notMem hi]
    have hh (j : J) : s.card + (m + Finsupp.single j 1).degree = s.card+1+m.degree := by
      rw [map_add,Finsupp.degree_single]
      omega
    simp only [layer_basis,hh]
    split <;> simp [Shell.insert_basis]
  exact DFunLike.congr_fun he x

theorem boundary_face (h l : ℕ) (x : Total p A J) :
    boundary p A J (face p A J h (l+1) x) = face p A J h l (boundary p A J x) := by
  apply ext
  intro s
  rw [get_face,get_boundary,get_boundary]
  by_cases hs : s.card = l
  · rw [ite_eq_left hs,map_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ s
    · rw [ite_eq_left hi,ite_eq_left hi,map_zero]
    rw [ite_eq_right hi,ite_eq_right hi,get_face,ite_eq_left (by rw [card_insert_of_notMem hi,hs]),
      map_smul,shift_layer h hi]
  rw [ite_eq_right hs]
  apply sum_eq_zero
  intro i _
  split
  · rfl
  · rename_i hi
    rw [get_face,ite_eq_right (by rw [card_insert_of_notMem hi]; omega),map_zero,smul_zero]

lemma face_start (h : ℕ) (x : Total p A J) :
    face p A J h 0 x = put ∅ (Shell.layer p Shell.degree h (get ∅ x)) := by
  apply ext
  intro s
  rw [get_face]
  by_cases hs : s = ∅
  · subst s
    rw [card_empty,ite_eq_left rfl,get_put]
    simp only [zero_add] <;> rfl
  rw [ite_eq_right (mt card_eq_zero.mp hs),get_put_ne hs]

lemma face_above (h l : ℕ) (x : Total p A J) :
    get ∅ (face p A J h (l+1) x) = 0 := by
  rw [get_face,card_empty,ite_eq_right (Nat.succ_ne_zero _).symm]

lemma cut_face (h l : ℕ) (x : Total p A J) :
    truncProj (cutoff A J h) (face p A J h l x) = face p A J h l x := by
  have he : (truncProj (cutoff A J h)).comp (face p A J h l) = face p A J h l := by
    apply ext_basis
    rintro ⟨s,e⟩ m
    rw [ContinuousLinearMap.comp_apply,face_basis]
    split
    · rename_i hh
      simp only [trunc_basis,cutoff,limit_mem,ite_eq_left hh.2.le]
    · rw [map_zero]
  exact DFunLike.congr_fun he x

lemma face_cut (h l : ℕ) (x : Total p A J) :
    face p A J h l (truncProj (cutoff A J h) x) = face p A J h l x := by
  have he : (face p A J h l).comp (truncProj (cutoff A J h)) = face p A J h l := by
    apply ext_basis
    rintro ⟨s,e⟩ m
    simp only [ContinuousLinearMap.comp_apply,trunc_basis,cutoff,limit_mem]
    split
    · rfl
    · rename_i hn
      rw [map_zero,face_basis,ite_eq_right (fun hh => hn hh.2.le)]
  exact DFunLike.congr_fun he x

end GpFruit.Rank.Facial
end
end

section
open GammaDwork Finset Module GpFruit.Fiber GpFruit.Silent.Tate
open GpFruit.Word.Slots (Relation relationAction relation_single)
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B : Type} [LinearOrder A] [Fintype A]
  [Fintype B] {d k h l : ℕ}

def vector (p : ℕ) [Fact p.Prime] (z : Relation A B h l) : Total p A (Option B) :=
  basis p (z.s,z.letter) z.v

def place (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [Fintype B] (h l : ℕ) :
    (Relation A B h l → ℂ_[p]) →ₗ[ℂ_[p]] Total p A (Option B) where
  toFun f := ∑ z, f z • vector p z
  map_add' x y := by simp only [Pi.add_apply,add_smul,sum_add_distrib]
  map_smul' r x := by simp only [Pi.smul_apply,smul_smul,Finset.smul_sum,
    RingHom.id_apply,smul_eq_mul]

lemma place_apply (f : Relation A B h l → ℂ_[p]) :
    place p A B h l f = ∑ z, f z • vector p z := rfl

lemma place_single (z : Relation A B h l) :
    place p A B h l (Pi.single z 1) = vector p z := by
  rw [place_apply,sum_eq_single z]
  · rw [Pi.single_eq_same,one_smul]
  · intro t _ ht
    rw [Pi.single_eq_of_ne ht,zero_smul]
  · simp

lemma place_coord (f : Relation A B h l → ℂ_[p]) (z : Relation A B h l) :
    place p A B h l f ((z.s,z.letter),z.v) = f z := by
  rw [place_apply,WeightedC0.sum_apply,sum_eq_single z]
  · simp [vector,WeightedC0.smul_apply,basis_apply]
  · intro t _ ht
    have hn : ¬((z.s,z.letter) = (t.s,t.letter) ∧ z.v = t.v) := by
      rintro ⟨he,hv⟩
      exact ht (Relation.ext (Prod.mk.inj he).1 (Prod.mk.inj he).2 hv).symm
    rw [WeightedC0.smul_apply,vector,basis_apply,ite_eq_right hn,mul_zero]
  · simp

theorem place_inj : Function.Injective (place p A B h l) := by
  intro f g he
  funext z
  rw [← place_coord f,← place_coord g,he]

lemma face_place (f : Relation A B h l → ℂ_[p]) :
    face p A _ h l (place p A B h l f) = place p A B h l f := by
  rw [place_apply,map_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul,vector,face_basis,ite_eq_left ⟨z.size,by rw [z.size,z.height]⟩]

lemma mask_basis (s : Finset A) (e : A → Option B) (m : Option B →₀ ℕ) :
    mask p A none (basis p (s,e) m) = basis p (s,Ordered.fill none s e) m := by
  rw [← put_basis,mask,signed_one,Tensor.relabel_basis,put_basis]

lemma mask_vector (z : Relation A B h l) :
    mask p A none (vector p z) = vector p z := by
  have hv : Ordered.fill none z.s z.letter = z.letter := by
    funext i
    by_cases hi : i ∈ z.s
    · simp [Ordered.fill,hi,z.forced i hi]
    · simp [Ordered.fill,hi]
  rw [vector,mask_basis,hv]

variable (e : A ≃ Fin d ⊕ Fin k)

lemma mark_vector (z : Relation A B h l) :
    marked p e none (vector p z) =
      place p A B h l ((relationAction ℂ_[p] e B h l).project (Pi.single z 1)) := by
  rw [marked,ContinuousLinearMap.comp_apply,mask_vector,projector,Nuclear.average_apply,
    Word.Slots.Signed.project_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [relation_single,map_smul,place_single,characterAction,ContinuousLinearMap.smul_apply,
    Silent.Tate.action,vector,← put_basis,signed_put,reorder_basis,put_basis,smul_smul]
  rfl

lemma mark_place (f : Relation A B h l → ℂ_[p]) :
    marked p e none (place p A B h l f) =
      place p A B h l ((relationAction ℂ_[p] e B h l).project f) := by
  have hh : f = ∑ z, f z • (Pi.single z 1 : Relation A B h l → ℂ_[p]) := by
    funext z
    simp [Finset.sum_apply,Pi.smul_apply,Pi.single_apply,smul_eq_mul,mul_ite]
  conv_lhs => rw [place_apply,map_sum]
  conv_rhs => rw [hh,map_sum,map_sum]
  apply sum_congr rfl
  intro z _
  rw [map_smul,mark_vector,map_smul,map_smul]

def cell (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h l : ℕ) :
    Submodule ℂ_[p] (Total p A (Option B)) :=
  (relationAction ℂ_[p] e B h l).component.map (place p A B h l)

theorem cell_rank (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type)
    [Fintype B] (h l : ℕ) :
    finrank ℂ_[p] (cell p e B h l) =
      finrank ℂ_[p] (relationAction ℂ_[p] e B h l).component :=
  (Submodule.equivMapOfInjective (place p A B h l) place_inj
    (relationAction ℂ_[p] e B h l).component).symm.finrank_eq

lemma cell_finite (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h l : ℕ) : Module.Finite ℂ_[p] (cell p e B h l) := by
  exact Module.Finite.equiv (Submodule.equivMapOfInjective (place p A B h l) place_inj
    (relationAction ℂ_[p] e B h l).component)

lemma cell_top (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type)
    [Fintype B] (h : ℕ) : cell p e B h (d+2) = ⊥ := by
  rw [cell,← Word.Slots.Signed.project_range,Word.Slots.relation_top ℂ_[p] e B h (d+2) (by omega),
    LinearMap.range_zero,Submodule.map_bot]

lemma mark_basis_mem (h l : ℕ) (s : Finset A) (w : A → Option B) (m : Option B →₀ ℕ) :
    marked p e none (face p A _ h l (basis p (s,w) m)) ∈ cell p e B h l := by
  rw [face_basis]
  split
  · rename_i hh
    let z : Relation A B h l :=
      ⟨s,Ordered.fill none s w,m,hh.1,fun _ hi => by simp [Ordered.fill,hi],by rw [← hh.1]; exact hh.2⟩
    have he : mask p A (none : Option B) (basis p (s,w) m) = vector p z := mask_basis s w m
    have hz : marked p e none (basis p (s,w) m) = marked p e none (vector p z) := by
      rw [marked,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,he,mask_vector]
    rw [hz,mark_vector]
    exact ⟨_,(relationAction ℂ_[p] e B h l).project_mem _,rfl⟩
  · rw [map_zero]
    exact zero_mem _

lemma mark_mem (h l : ℕ) (x : Total p A (Option B)) :
    marked p e none (face p A _ h l x) ∈ cell p e B h l := by
  let t := cutoff A (Option B) h
  have he : truncProj t x = ∑ i ∈ t, x i • basis p i.1 i.2 := by
    apply WeightedC0.ext
    rintro ⟨z,u⟩
    rw [truncProj_apply,WeightedC0.sum_apply]
    have hz (i) (hi : i ≠ (z,u)) : (x i • basis p i.1 i.2) (z,u) = 0 := by
      obtain ⟨w,v⟩ := i
      have hn : ¬(z = w ∧ u = v) := fun hh => hi (Prod.ext hh.1 hh.2).symm
      rw [WeightedC0.smul_apply,basis_apply,ite_eq_right hn,mul_zero]
    by_cases hi : (z,u) ∈ t
    · rw [sum_eq_single_of_mem _ hi (fun i _ hn => hz i hn)]
      simp [hi,WeightedC0.smul_apply,basis_apply]
    rw [ite_eq_right hi]
    exact (sum_eq_zero (fun i hm => hz i (by rintro rfl; exact hi hm))).symm
  rw [← face_cut h l x,show cutoff A (Option B) h = t from rfl,he,map_sum,map_sum]
  apply Submodule.sum_mem
  rintro ⟨⟨s,w⟩,m⟩ _
  rw [map_smul,map_smul]
  exact Submodule.smul_mem _ _ (mark_basis_mem e h l s w m)

theorem mem_cell (h l : ℕ) (x : Total p A (Option B)) :
    x ∈ cell p e B h l ↔ face p A _ h l x = x ∧ marked p e none x = x := by
  constructor
  · rintro ⟨f,hf,rfl⟩
    refine ⟨face_place f,?_⟩
    rw [mark_place,(relationAction ℂ_[p] e B h l).project_fix hf]
  · rintro ⟨hf,hm⟩
    have hz := mark_mem e h l x
    rwa [hf,hm] at hz

end GpFruit.Rank.Facial
end
end

section
open GammaDwork Finset Module GpFruit.Fiber GpFruit.Silent.Tate
open scoped Classical
noncomputable section
namespace GpFruit.Rank.Facial

variable {p : ℕ} [Fact p.Prime] {A B J : Type} [Fintype A] [LinearOrder A]
  [Fintype B] [Fintype J] {d k r h l : ℕ}

abbrev rowAverage (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (J : Type) :
    Operator p (A → J) J :=
  Word.Column.rowMean e p J

abbrev saturated (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k) (B : Type) [Fintype B] (h : ℕ) :
    Submodule ℂ_[p] (Shell.Space p A (Option B)) :=
  Word.Column.shellImage e p B h

variable (e : A ≃ Fin d ⊕ Fin k)

theorem shell_average (c : J) :
    (Shell.P p A c).comp (rowAverage p e J) =
      Nuclear.average (fun g => markSign p d k g • shellAction p c (markedAction e g)) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [ContinuousLinearMap.comp_apply,rowAverage,Word.Column.rowMean,Nuclear.average_apply,map_smul,map_sum,
    Nuclear.average_apply]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [ContinuousLinearMap.smul_apply,map_smul,ContinuousLinearMap.smul_apply]
  rfl

theorem quotient_range (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) :
    LinearMap.range (characterQuotient (markedAction e) (markSign p d k) h B) =
      saturated p e B h :=
  characterQuotient_range (markedAction e) (markSign p d k) h B

lemma mark_empty (c : J) (x : Shell.Space p A J) :
    marked p e c (put ∅ x) = put ∅ (rowAverage p e J x) := by
  have hm : mask p A c (put ∅ x) = put ∅ x := by
    have hi : Tensor.relabel p J (Ordered.fill c (∅ : Finset A)) =
        (1 : Operator p (A → J) J) := by
      apply ext_basis
      intro w m
      rw [Tensor.relabel_basis]
      have he : Ordered.fill c (∅ : Finset A) w = w := by funext i; simp [Ordered.fill]
      rw [he]
      rfl
    rw [mask,signed_one,hi]
    rfl
  rw [marked,ContinuousLinearMap.comp_apply,hm,projector,Nuclear.average_apply,
    rowAverage,Word.Column.rowMean,Nuclear.average_apply,map_smul,map_sum]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [characterAction,ContinuousLinearMap.smul_apply,Silent.Tate.action,signed_put,
    ContinuousLinearMap.smul_apply,map_smul]
  simp [twist,Digits.send,markSign,markedAction,Word.Slots.char,Word.Slots.perm]

lemma ground_image (h : ℕ) :
    (cell p e B h 0).map (ground p A none).toLinearMap =
      (saturated p e B h).map (put (∅ : Finset A)).toLinearMap := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h 0 x).mp hx
    refine ⟨_,⟨get ∅ x,rfl⟩,?_⟩
    change put ∅ (Shell.P p A none (rowAverage p e (Option B)
      (Shell.layer p Shell.degree h (get ∅ x)))) = ground p A none x
    have he : marked p e none (face p A _ h 0 x) = x := by rw [hf,hm]
    rw [face_start,mark_empty] at he
    conv_rhs => rw [← he,ground_apply,get_put]
  · rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    refine ⟨_,mark_mem e h 0 (put ∅ z),?_⟩
    change ground p A none (marked p e none (face p A _ h 0 (put ∅ z))) =
      put ∅ (Shell.P p A none (rowAverage p e (Option B) (Shell.layer p Shell.degree h z)))
    rw [face_start,get_put,mark_empty,ground_apply,get_put]

def groundEquiv (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) :
    ((cell p e B h 0).map (ground p A none).toLinearMap) ≃ₗ[ℂ_[p]]
      (saturated p e B h) := by
  have hi : Function.Injective
      (put (∅ : Finset A) : Shell.Space p A (Option B) →L[ℂ_[p]] Total p A (Option B)) := by
    intro x y he
    rw [← get_put (∅ : Finset A) x,he,get_put]
  rw [ground_image]
  exact (Submodule.equivMapOfInjective (put (∅ : Finset A)).toLinearMap hi
    (saturated p e B h)).symm

theorem saturated_finite (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (h : ℕ) : Module.Finite ℂ_[p] (saturated p e B h) := by
  letI := cell_finite p e B h 0
  exact Module.Finite.equiv (groundEquiv p e B h)

lemma ground_rank (h : ℕ) :
    finrank ℂ_[p] ((cell p e B h 0).map (ground p A none).toLinearMap) =
      finrank ℂ_[p] (saturated p e B h) :=
  (groundEquiv p e B h).finrank_eq

def out (p : ℕ) [Fact p.Prime] (A B : Type) [Fintype A] [LinearOrder A] [Fintype B] :
    ℕ → CubeOp p A (Option B) (Option B)
  | 0 => ground p A none
  | _+1 => boundary p A (Option B)

lemma out_zero {x : Total p A (Option B)} (hx : x ∈ cell p e B h l) :
    out p A B l x = 0 ↔ boundary p A _ x = 0 ∧ ground p A none x = 0 := by
  have hf := ((mem_cell e h l x).mp hx).1
  cases l with
  | zero =>
    have he : boundary p A _ x = 0 := by rw [← hf,face_start,boundary_ground]
    rw [out,and_iff_right he]
  | succ i =>
    have he : ground p A none x = 0 := by
      rw [← hf,ground_apply,face_above,map_zero,map_zero]
    rw [out,and_iff_left he]

theorem cell_exact (hd : d < Fintype.card B) (h l : ℕ) :
    cell p e B h l ⊓ LinearMap.ker (out p A B l).toLinearMap =
      (cell p e B h (l+1)).map (boundary p A (Option B)).toLinearMap := by
  apply le_antisymm
  · rintro x ⟨hx,he⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h l x).mp hx
    obtain ⟨hdx,hgx⟩ := (out_zero e hx).mp (LinearMap.mem_ker.mp he)
    obtain ⟨y,hy⟩ := truncated_exact e hd h x hdx
    have ht : truncProj (cutoff A (Option B) h) x = x := by rw [← hf,cut_face]
    rw [ht,remainder_apply,hgx,sub_zero,hm] at hy
    refine ⟨_,mark_mem e h (l+1) y,?_⟩
    change boundary p A _ (marked p e none (face p A _ h (l+1) y)) = x
    rw [marked_chain,boundary_face,hy,hf,hm]
  · rintro _ ⟨y,hy,rfl⟩
    obtain ⟨hf,hm⟩ := (mem_cell e h (l+1) y).mp hy
    have hz : boundary p A _ y ∈ cell p e B h l := by
      apply (mem_cell e h l _).mpr
      constructor
      · rw [← boundary_face,hf]
      · rw [← marked_chain,hm]
    exact ⟨hz,LinearMap.mem_ker.mpr ((out_zero e hz).mpr ⟨square y,ground_zero none y⟩)⟩

lemma image_nullity {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) [Module.Finite K S] (f : Module.End K V) :
    finrank K S = finrank K (S.map f) + finrank K ↥(S ⊓ LinearMap.ker f : Submodule K V) := by
  let F := f.comp S.subtype
  have hr : LinearMap.range F = S.map f := by
    unfold F
    rw [LinearMap.range_comp,Submodule.range_subtype]
  have hk : (LinearMap.ker F).map S.subtype = S ⊓ LinearMap.ker f := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨z.property,hz⟩
    · rintro ⟨hx,hz⟩
      exact ⟨⟨x,hx⟩,hz,rfl⟩
  rw [← hr,← hk,Submodule.finrank_map_subtype_eq,F.finrank_range_add_finrank_ker]

lemma cancel_adjacent (f : ℕ → ℤ) (L : ℕ) :
    (∑ i ∈ range L, (-1 : ℤ)^i * (f i + f (i+1))) = f 0 - (-1 : ℤ)^L * f L := by
  induction L with
  | zero => simp
  | succ L ih => rw [sum_range_succ,ih,pow_succ]; ring

theorem saturated_euler (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin k)
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (saturated p e B h) : ℤ) =
      ∑ l ∈ range (d+2), (-1 : ℤ)^l *
        finrank ℂ_[p] (Word.Slots.relationAction ℂ_[p] e B h l).component := by
  let f := fun i => (finrank ℂ_[p] ((cell p e B h i).map (out p A B i).toLinearMap) : ℤ)
  have hi (i : ℕ) : (finrank ℂ_[p] (Word.Slots.relationAction ℂ_[p] e B h i).component : ℤ) =
      f i + f (i+1) := by
    letI := cell_finite p e B h i
    rw [← cell_rank p e B h i,image_nullity (cell p e B h i) (out p A B i).toLinearMap,
      cell_exact (p := p) e hd h i,Nat.cast_add] <;> rfl
  have hz : f (d+2) = 0 := by
    have he : (cell p e B h (d+2)).map (out p A B (d+2)).toLinearMap = ⊥ := by
      rw [cell_top p e B h,Submodule.map_bot]
    exact (congrArg (fun S : Submodule ℂ_[p] (Total p A (Option B)) =>
      (finrank ℂ_[p] S : ℤ)) he).trans (by simp)
  simp_rw [hi]
  rw [cancel_adjacent,hz,mul_zero,sub_zero]
  exact congrArg (fun i : ℕ => (i : ℤ)) (ground_rank (p := p) (B := B) e h).symm

theorem saturated_dimension (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (saturated p e B h) : ℤ) =
      layerTerm r (Fintype.card B) d 0 h 0 := by
  rw [saturated_euler p e B hd,Word.Slots.relation_euler ℂ_[p] e B]

theorem quotient_dimension (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    (finrank ℂ_[p] (LinearMap.range
      (characterQuotient (markedAction e) (markSign p d (r-d)) h B)) : ℤ) =
        layerTerm r (Fintype.card B) d 0 h 0 := by
  rw [quotient_range,saturated_dimension (r := r) p e B hd]

theorem word_ground (p : ℕ) [Fact p.Prime] (e : A ≃ Fin d ⊕ Fin (r-d))
    (B J : Type) [Fintype B] (hd : d < Fintype.card B) (h : ℕ) :
    Word.Column.GroundRank e J ℂ_[p] B h :=
  Word.Column.ground_of_shell e J p (saturated_dimension (r := r) p e B hd h)

end GpFruit.Rank.Facial
end
end
end
