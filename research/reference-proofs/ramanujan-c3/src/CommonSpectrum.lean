import FlagSpectrum
import Conjectures.GeneralizedRamanujan.SimultaneousFlagBasis

/- EDGE-Public IV C3. Simultaneous splittings inside a reductive group.
https://github.com/LUOLINGc325/EDGE-Public/tree/main/papers/function-field-ramanujan-and-reciprocity -/

section SourceProjector
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {J : Subgroup (End ℂ V)ˣ}

abbrev tangent (J : Subgroup (End ℂ V)ˣ) := Submodule.span ℂ (directions J)

lemma stable_tangent (hc : UnitClosed J) : stable J (tangent J) := by
  intro g X hx
  obtain ⟨u,hu,hk⟩ := (linear_directions hc X).mp hx
  exact (linear_directions hc _).mpr ⟨_,conjugate g hu,fun z =>
    J.mul_mem (J.mul_mem g.property (hk z)) (J.inv_mem g.property)⟩

lemma nondegenerate (hc : UnitClosed J) (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥) :
    ∀ X ∈ tangent J, (∀ Z ∈ tangent J, LinearMap.trace ℂ V (X * Z) = 0) → X = 0 := by
  let L := tangent J
  let S := L ⊓ orth L (LinearMap.id : End ℂ V →ₗ[ℂ] End ℂ V)
  have hl := stable_tangent hc
  have hs : stable J S := orth_stable hl hl (fun g X _ Y _ => trace_act g X Y) le_rfl
  have hn : ∀ X ∈ S, IsNilpotent X := by
    intro X hx
    exact radical_nil hc ((linear_directions hc X).mp hx.1)
      fun Y hy => hx.2 Y (Submodule.subset_span hy)
  have hr : reduced J L := group_reduced red (fun X => (linear_directions hc X).mp)
  exact fun X hx h => hr S inf_le_left hs hn X ⟨hx,h⟩

structure Projector (J : Subgroup (End ℂ V)ˣ) where
  P : End ℂ (End ℂ V)
  mem : ∀ X, P X ∈ tangent J
  fixed : ∀ X ∈ tangent J, P X = X
  equiv : ∀ (g : J) X, P (act g X) = act g (P X)

theorem projector (hc : UnitClosed J) (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥) :
    Nonempty (Projector J) := by
  have hd := nondegenerate hc red
  choose p hp he using choose_orthogonal (tangent J) hd
  have h (X Z) (hz : Z ∈ tangent J) :
      LinearMap.trace ℂ V (p X * Z) = LinearMap.trace ℂ V (X * Z) := by
    have e := he X Z hz
    rw [sub_mul,map_sub,sub_eq_zero] at e
    exact e.symm
  have unique (X Y : End ℂ V) (hy : Y ∈ tangent J)
      (e : ∀ Z ∈ tangent J, LinearMap.trace ℂ V (Y * Z) = LinearMap.trace ℂ V (X * Z)) :
      p X = Y := by
    apply sub_eq_zero.mp
    apply hd _ ((tangent J).sub_mem (hp _) hy)
    intro Z hz
    rw [sub_mul,map_sub,h X Z hz,e Z hz,sub_self]
  let P : End ℂ (End ℂ V) := {
    toFun := p
    map_add' := fun X Y => unique _ _ ((tangent J).add_mem (hp X) (hp Y)) (by
      intro Z hz; rw [add_mul,add_mul,map_add,map_add,h X Z hz,h Y Z hz])
    map_smul' := fun c X => unique _ _ ((tangent J).smul_mem c (hp X)) (by
      intro Z hz; rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,h X Z hz]; rfl) }
  refine ⟨P,hp,fun X hx => unique X X hx (fun _ _ => rfl),?_⟩
  intro g X
  apply unique _ _ (stable_tangent hc g _ (hp X))
  intro Z hz
  rw [trace_act,trace_act,h _ _ (stable_tangent hc g⁻¹ Z hz)]


end GRHull
end
end SourceProjector

section SourceDegree
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
open ResearchSupport.Defs.Ramanujan.C3.PolynomialFlow
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (b : Frame m V) (w : Weights m)

def linearDiag (t : Fin m → ℂ) : End ℂ V := b.constr ℂ fun i => t i • b i
theorem linearDiag_apply (t : Fin m → ℂ) (i : Fin m) :
    linearDiag b t (b i) = t i • b i := by rw [linearDiag,Basis.constr_basis]

def atom (i : Fin m) := (b.coord i).smulRight (b i)
lemma linearDiag_sum (t : Fin m → ℂ) : linearDiag b t = ∑ i, t i • atom b i := by
  apply b.ext
  intro i
  rw [linearDiag_apply,LinearMap.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [atom,Basis.coord_apply]
  · intro j _ hj
    simp [atom,Basis.coord_apply,hj]

def degree : End ℂ V := linearDiag b fun i => (w i : ℂ)
def lineOp (z : ℂ) : End ℂ V := linearDiag b fun i => Complex.exp (w i * z)

theorem degree_apply (i) : degree b w (b i) = (w i : ℂ) • b i := linearDiag_apply _ _ _
theorem line_apply (z i) : lineOp b w z (b i) = Complex.exp (w i * z) • b i := linearDiag_apply _ _ _

theorem line_zero : lineOp b w 0 = 1 := by
  apply b.ext
  intro i
  simp [line_apply]

theorem line_add (z t : ℂ) : lineOp b w (z+t) = lineOp b w z * lineOp b w t := by
  apply b.ext
  intro i
  rw [mul_apply_eq_comp,line_apply,line_apply,map_smul,line_apply,smul_smul,
    mul_add,Complex.exp_add,mul_comm (Complex.exp _)]

def path (z : ℂ) : (End ℂ V)ˣ :=
  ⟨lineOp b w z,lineOp b w (-z),by rw [← line_add,add_neg_cancel,line_zero],
    by rw [← line_add,neg_add_cancel,line_zero]⟩

lemma path_zero : path b w 0 = 1 := Units.ext (line_zero b w)
lemma path_neg (z) : (path b w z)⁻¹ = path b w (-z) := Units.ext rfl
lemma path_add (z t) : path b w (z+t) = path b w z * path b w t := Units.ext (line_add b w z t)
lemma path_tor : path b w (-Complex.log 2) = tor b w := by
  symm
  apply scale_iff.mp
  intro i
  change lineOp b w _ _ = _
  rw [line_apply,mul_neg,← neg_mul,← Int.cast_neg,Complex.exp_int_mul,Complex.exp_log (by norm_num)]

lemma path_pow (n : ℕ) : path b w (n * -Complex.log 2) = tor b w ^ n := by
  induction n with
  | zero => simp [path_zero]
  | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,path_add,ih,path_tor,pow_succ]

lemma line_jet (z : ℂ) : Jet (lineOp b w) z (lineOp b w z * degree b w) := by
  intro l
  have e : lineOp b w z * degree b w =
      linearDiag b (fun i => Complex.exp (w i * z) * w i) := by
    apply b.ext
    intro i
    rw [mul_apply_eq_comp,degree_apply,map_smul,line_apply,smul_smul,linearDiag_apply,mul_comm]
  rw [e]
  simp only [lineOp,linearDiag_sum,map_sum,map_smul,smul_eq_mul]
  apply HasDerivAt.fun_sum
  intro i _
  simpa only [mul_one] using
    (((hasDerivAt_id' z).const_mul (w i : ℂ)).cexp.mul_const (l (atom b i)))

lemma path_flow : UnitFlow (degree b w) (path b w) := by
  refine ⟨⟨line_zero _ _,?_⟩,path_neg b w⟩
  intro l v z
  exact line_jet b w z (l.comp (LinearMap.applyₗ v))

lemma path_jet (z : ℂ) : Jet (fun t => both (path b w t)) z (fieldAt (both (path b w z)) (degree b w)) := by
  have h : Jet (fun t => lineOp b w (-t)) z (-(degree b w * lineOp b w (-z))) := by
    intro l
    have e : degree b w * lineOp b w (-z) = lineOp b w (-z) * degree b w := by
      apply b.ext
      intro i
      rw [mul_apply_eq_comp,mul_apply_eq_comp,line_apply,degree_apply,map_smul,map_smul,
        line_apply,degree_apply,smul_smul,smul_smul,mul_comm]
    rw [e]
    simpa [Function.comp_def] using (line_jet b w (-z) l).comp z (hasDerivAt_id' z).neg
  exact jet_pair (line_jet b w z) h

variable [FiniteDimensional ℂ V] {J : Subgroup (End ℂ V)ˣ}

theorem tor_mem (hc : UnitClosed J) (h : degree b w ∈ tangent J) : tor b w ∈ J := by
  rw [← path_tor]
  exact in_group hc h _ (path_zero b w) (path_jet b w) _


end GRHull
end
end SourceDegree

section SourceCurve
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3 MvPolynomial
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    (b : Frame m V) (w : Weights m)

def ExpPoly (f : ℂ → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : I → ℤ) (c : I → ℂ),
    ∀ z, f z = ∑ i, c i * Complex.exp (a i * z)

lemma ExpPoly.add {f h} (hf : ExpPoly f) (hh : ExpPoly h) :
    ExpPoly (fun z => f z + h z) := by
  obtain ⟨I,_,a,c,hf⟩ := hf
  obtain ⟨J,_,d,e,hh⟩ := hh
  refine ⟨I ⊕ J,inferInstance,Sum.elim a d,Sum.elim c e,fun z => ?_⟩
  change f z + h z = _
  rw [Fintype.sum_sum_type,hf,hh]
  rfl

lemma ExpPoly.mul {f h} (hf : ExpPoly f) (hh : ExpPoly h) :
    ExpPoly (fun z => f z * h z) := by
  obtain ⟨I,_,a,c,hf⟩ := hf
  obtain ⟨J,_,d,e,hh⟩ := hh
  refine ⟨I × J,inferInstance,fun i => a i.1 + d i.2,fun i => c i.1 * e i.2,fun z => ?_⟩
  change f z * h z = _
  rw [Fintype.sum_prod_type,hf,hh,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_add,add_mul,Complex.exp_add]
  ring

lemma ExpPoly.zero {f} (hf : ExpPoly f) (h : ∀ n : ℕ, f (n * -Complex.log 2) = 0) (z : ℂ) :
    f z = 0 := by
  obtain ⟨I,_,a,c,hf⟩ := hf
  rw [hf]
  apply moment _ (fun i => (2:ℂ)^(-a i))
  · intro n
    rw [← h n,hf]
    apply Finset.sum_congr rfl
    intro i _
    rw [show (a i:ℂ) * (n * -Complex.log 2) = (n:ℂ) * ((-a i:ℤ) * Complex.log 2)
      by push_cast;ring,Complex.exp_nat_mul,Complex.exp_int_mul,Complex.exp_log (by norm_num)]
  · intro i j e
    have eq : a i = a j := neg_injective (dyadic_inj e)
    rw [eq]

lemma line_poly (l : Dual ℂ (End ℂ V)) (r : Bool) :
    ExpPoly (fun z => l (if r then (path b w z).val else ((path b w z)⁻¹).val)) := by
  refine ⟨Fin m,inferInstance,fun i => if r then w i else -w i,fun i => l (atom b i),fun z => ?_⟩
  cases r
  · change l (lineOp b w (-z)) = _
    simp [lineOp,linearDiag_sum,map_sum,smul_eq_mul,mul_comm]
  · change l (lineOp b w z) = _
    simp [lineOp,linearDiag_sum,map_sum,smul_eq_mul,mul_comm]

lemma test_poly (p : Equation V) : ExpPoly (fun z => test p (path b w z)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit,inferInstance,fun _ => 0,fun _ => a,fun z => ?_⟩
    simp [test,tupleEval]
  | add p q hp hq =>
    simpa only [test,tupleEval,map_add] using hp.add hq
  | mul_X p i hp =>
    simpa only [test,tupleEval,map_mul,eval_X] using hp.mul (line_poly b w i.2.2 i.2.1)

theorem degree_mem {J : Subgroup (End ℂ V)ˣ} (hc : UnitClosed J) (h : tor b w ∈ J) :
    degree b w ∈ tangent J := by
  apply Submodule.subset_span
  refine ⟨path b w,path_flow b w,fun z => hc _ fun p hp => ?_⟩
  apply (test_poly b w p).zero _ z
  intro n
  rw [path_pow]
  exact hp _ (J.pow_mem h n)


end GRHull
end
end SourceCurve

section SourceEntries69
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {J : Subgroup (End ℂ V)ˣ} {b a : Frame m V} {w v : Weights m}
    {X Y : End ℂ V} {d : ℤ}

abbrev entry (b : Frame m V) (X : End ℂ V) (i j : Fin m) := b.coord i (X (b j))
abbrev Up (b : Frame m V) (w : Weights m) := Shift b w b w

lemma Shift.mono {k : ℤ} (hx : Shift b w a v X d) (hk : k ≤ d) : Shift b w a v X k :=
  fun i j h => (add_le_add_right hk _).trans (hx i j h)
lemma Shift.zero (b a : Frame m V) (w v : Weights m) (d : ℤ) : Shift b w a v 0 d := by
  intro i j h
  simp at h
lemma Shift.plus (hx : Shift b w a v X d) (hy : Shift b w a v Y d) : Shift b w a v (X+Y) d := by
  intro i j h
  by_contra he
  have hz : b.coord i (X (a j)) = 0 := Classical.byContradiction fun hn => he (hx i j hn)
  have ht : b.coord i (Y (a j)) = 0 := Classical.byContradiction fun hn => he (hy i j hn)
  exact h (by rw [LinearMap.add_apply,map_add,hz,ht,zero_add])

lemma one_up (b : Frame m V) (w : Weights m) : Up b w 1 0 := by
  intro i j h
  by_cases e : i = j
  · simp [e]
  simp [Basis.coord_apply,e] at h

lemma diag_coord (b : Frame m V) (t : Fin m → ℂ) (i : Fin m) (x : V) :
    b.coord i (linearDiag b t x) = t i * b.coord i x := by
  have h : (b.coord i).comp (linearDiag b t) = t i • b.coord i := by
    apply b.ext
    intro j
    by_cases e : i = j
    · subst j
      simp [linearDiag_apply]
    simp [linearDiag_apply,Basis.coord_apply,e]
  exact LinearMap.congr_fun h x

lemma pair_entry (b : Frame m V) (w : Weights m) (X : End ℂ V) (i j : Fin m) :
    entry b ((tor b w).val * X * ((tor b w)⁻¹).val) i j =
    (2:ℂ) ^ (w j - w i) * entry b X i j := by
  change b.coord i ((diag b w * X * diag b (-w)) (b j)) = _
  rw [mul_apply_eq_comp,diag_basis,map_smul,map_smul,mul_apply_eq_comp,Pi.neg_apply,neg_neg]
  change (2:ℂ) ^ (w j) * b.coord i (linearDiag b (fun k => (2:ℂ)^(-w k)) (X (b j))) = _
  rw [diag_coord,sub_eq_add_neg,zpow_add₀ (by norm_num : (2:ℂ) ≠ 0),mul_assoc]

lemma entry_ext (b : Frame m V) (h : ∀ i j, entry b X i j = entry b Y i j) : X = Y := by
  apply b.ext
  intro j
  apply b.repr.injective
  ext i
  exact h i j

def elementary (b : Frame m V) (i j : Fin m) := (b.coord j).smulRight (b i)
lemma elementary_entry (b : Frame m V) (i j k l : Fin m) :
    entry b (elementary b i j) k l = if k = i ∧ l = j then 1 else 0 := by
  by_cases h : k = i <;> by_cases e : l = j <;>
    simp [entry,elementary,Basis.coord_apply,h,e]

lemma conjugate_atom (b : Frame m V) (w : Weights m) (i j : Fin m)
    (hg : tor b w ∈ J) :
    act (⟨tor b w,hg⟩ : J) (elementary b i j) =
      (2:ℂ)^(w j-w i) • elementary b i j := by
  apply entry_ext b
  intro k l
  change entry b ((tor b w).val * _ * ((tor b w)⁻¹).val) k l = _
  rw [pair_entry]
  change _ = b.coord k ((2:ℂ)^(w j-w i) • elementary b i j (b l))
  rw [map_smul,smul_eq_mul]
  change _ = _ * entry b (elementary b i j) k l
  rw [elementary_entry]
  split
  next h => rw [h.1,h.2]
  next => simp

lemma entries_sum (b : Frame m V) (X : End ℂ V) :
    X = ∑ i, ∑ j, entry b X i j • elementary b i j := by
  apply b.ext
  intro k
  simp only [LinearMap.sum_apply,LinearMap.smul_apply]
  have h (i j) : elementary b i j (b k) = if j = k then b i else 0 := by
    by_cases he : j = k <;> simp [elementary,Basis.coord_apply,he]
  simp only [h,smul_ite,smul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact (b.sum_repr _).symm

lemma project_shift (P : Projector J) (hg : tor b w ∈ J) (h : Up b w X d) :
    Up b w (P.P X) d := by
  intro i j hn
  by_contra he
  apply hn
  rw [entries_sum b X,map_sum,LinearMap.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro k _
  rw [map_sum,LinearMap.sum_apply,map_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
  by_cases hz : entry b X k l = 0
  · rw [hz,zero_mul]
  apply mul_eq_zero_of_right
  by_contra ht
  have ha := P.equiv (⟨_,hg⟩ : J) (elementary b k l)
  rw [conjugate_atom b w k l hg,map_smul] at ha
  have h1 := pair_entry b w (P.P (elementary b k l)) i j
  change entry b (act (⟨_,hg⟩ : J) _) i j = _ at h1
  rw [← ha] at h1
  unfold entry at h1
  rw [LinearMap.smul_apply,map_smul,smul_eq_mul] at h1
  have hh := dyadic_inj (mul_right_cancel₀ ht h1)
  have := h k l hz
  omega


end GRHull
end
end SourceEntries69

section SourceRepair
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {J : Subgroup (End ℂ V)ˣ} {b a : Frame m V} {w v : Weights m}
    {X Y : End ℂ V} {d : ℤ}

def repair (b : Frame m V) (w : Weights m) (R : End ℂ V) : End ℂ V :=
  b.constr ℂ fun j => ∑ i, (entry b R i j / ((w j:ℂ) - w i)) • b i

lemma repair_entry (b : Frame m V) (w : Weights m) (R : End ℂ V) (i j) :
    entry b (repair b w R) i j = entry b R i j / ((w j:ℂ) - w i) := by
  unfold entry repair
  rw [Basis.constr_basis,map_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro k _ hk
    simp [Basis.coord_apply,hk]

lemma repair_up (w : Weights m) (h : Up b v X d) : Up b v (repair b w X) d := by
  intro i j hn
  apply h i j
  intro he
  apply hn
  change entry _ _ _ _ = _
  rw [repair_entry,show entry b X i j = 0 from he,zero_div]

lemma degree_coord (b : Frame m V) (w : Weights m) (x : V) (i) :
    b.coord i (degree b w x) = (w i:ℂ) * b.coord i x := diag_coord _ _ _ _

lemma solve (h : Up b w X d) (hd : 0 < d) :
    degree b w * repair b w X - repair b w X * degree b w = -X := by
  apply entry_ext b
  intro i j
  unfold entry
  rw [LinearMap.sub_apply,map_sub,mul_apply_eq_comp,mul_apply_eq_comp,
    degree_coord,degree_apply,map_smul,map_smul,smul_eq_mul,LinearMap.neg_apply,map_neg]
  change _ * entry b (repair b w X) i j - _ * entry b (repair b w X) i j = -entry b X i j
  rw [repair_entry]
  by_cases e : entry b X i j = 0
  · simp [e]
  have := h i j e
  have hne : (w j:ℂ) ≠ (w i:ℂ) := by exact_mod_cast (show w j ≠ w i by omega)
  have hh := sub_ne_zero.mpr hne
  field_simp
  ring

lemma diag_up (b : Frame m V) (w v : Weights m) : Up b v (degree b w) 0 := by
  intro i j h
  by_cases he : i = j
  · simp [he]
  simp [degree_apply,Basis.coord_apply,he] at h

lemma refine_shift (hx : Up b w X 1) (n : ℕ) :
    ∃ Q R : End ℂ V, Up b w (Q-1) 1 ∧ Up b w R (n+1) ∧
      (∀ v, Up b v X 0 → Up b v (Q-1) 0 ∧ Up b v R 0) ∧
      (degree b w + X) * Q - Q * degree b w = R := by
  induction n with
  | zero =>
    refine ⟨1,X,?_,by simpa using hx,fun v hv => ⟨?_,hv⟩,by simp⟩
    · rw [sub_self]; exact Shift.zero _ _ _ _ _
    · rw [sub_self]; exact Shift.zero _ _ _ _ _
  | succ n ih =>
    obtain ⟨Q,R,hq,hr,hu,he⟩ := ih
    let H := repair b w R
    have hH := repair_up w hr
    refine ⟨Q+H,X*H,?_,?_,?_,?_⟩
    · rw [add_sub_right_comm]
      exact hq.plus (hH.mono (by omega))
    · push_cast
      exact hx.mul hH
    · intro v hv
      obtain ⟨hvQ,hvR⟩ := hu v hv
      have hvH := repair_up w hvR
      rw [add_sub_right_comm]
      exact ⟨hvQ.plus hvH,hv.mul hvH⟩
    · have h : degree b w * H - H * degree b w = -R := solve hr (by omega)
      rw [mul_add,add_mul Q,add_mul _ X H]
      calc
        _ = ((degree b w + X) * Q - Q * degree b w) +
            (degree b w * H - H * degree b w) + X*H := by abel
        _ = X * H := by rw [he,h,add_neg_cancel,zero_add]

lemma ceiling (b : Frame m V) (w : Weights m) :
    ∃ n : ℕ, ∀ X, Up b w X (n+1) → X = 0 := by
  obtain ⟨k,hk⟩ := (Set.finite_range fun p : Fin m × Fin m => w p.1 - w p.2).bddAbove
  refine ⟨k.toNat,fun X h => entry_ext b ?_⟩
  intro i j
  have he : w i - w j ≤ k := hk ⟨(i,j),rfl⟩
  have hz : entry b X i j = 0 := by
    by_contra hn
    have := h i j hn
    omega
  exact hz.trans (by simp [entry])

lemma up_nil (h : Up b w X 1) : IsNilpotent X := by
  have he (n : ℕ) : Up b w (X^n) n := by
    induction n with
    | zero => rw [pow_zero,Nat.cast_zero]; exact one_up _ _
    | succ n ih => rw [pow_succ',Nat.cast_succ]; exact h.mul ih
  obtain ⟨n,hn⟩ := ceiling b w
  exact ⟨n+1,hn _ (by simpa using he (n+1))⟩

lemma adjust (hx : Up b w (X - degree b w) 1) :
    ∃ Q : (End ℂ V)ˣ, X * Q.val = Q.val * degree b w ∧
      ∀ v, Up b v (X - degree b w) 0 → Up b v Q.val 0 := by
  obtain ⟨n,hn⟩ := ceiling b w
  obtain ⟨Q,R,hq,hr,hu,he⟩ := refine_shift hx n
  rw [hn _ hr,add_sub_cancel,sub_eq_zero] at he
  have hi : IsUnit Q := by simpa using (up_nil hq).isUnit_one_add
  refine ⟨hi.unit,by rw [hi.unit_spec]; exact he,fun v hv => ?_⟩
  rw [hi.unit_spec]
  simpa using (hu v hv).1.plus (one_up b v)


end GRHull
end
end SourceRepair

section SourceMove
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {J : Subgroup (End ℂ V)ˣ} {b a c : Frame m V} {w v t : Weights m}
    {X Y : End ℂ V} {d : ℤ}

lemma Shift.negate (hx : Shift b w a v X d) : Shift b w a v (-X) d := by
  intro i j h
  apply hx i j
  simpa only [LinearMap.neg_apply,map_neg,neg_ne_zero] using h

lemma Shift.minus (hx : Shift b w a v X d) (hy : Shift b w a v Y d) :
    Shift b w a v (X-Y) d := by
  rw [sub_eq_add_neg]
  exact hx.plus hy.negate

def upperSpace (b : Frame m V) (w : Weights m) : Submodule ℂ (End ℂ V) where
  carrier := {X | Up b w X 0}
  zero_mem' := Shift.zero _ _ _ _ _
  add_mem' := fun hx hy => Shift.plus hx hy
  smul_mem' := by
    intro z X hx i j h
    apply hx i j
    intro he
    exact h (by rw [LinearMap.smul_apply,map_smul,he,smul_zero])

lemma upper_inv {g : (End ℂ V)ˣ} (h : Up b w g.val 0) : Up b w (g⁻¹).val 0 := by
  let _ := Module.Finite.of_basis b
  let S := upperSpace b w
  let f : S →ₗ[ℂ] S := (LinearMap.mulLeft ℂ g.val).restrict
    (fun _ hx => h.mul hx)
  have hi : Function.Injective f := fun _ _ e =>
    Subtype.ext (g.isUnit.mul_right_inj.mp (congrArg Subtype.val e))
  obtain ⟨x,hx⟩ := LinearMap.surjective_of_injective hi ⟨1,one_up _ _⟩
  have e : g.val * x.val = 1 := congrArg Subtype.val hx
  have he := g.isUnit.mul_right_inj.mp (e.trans (Units.mul_inv g).symm)
  exact he ▸ (show Up b w x.val 0 from x.property)

abbrev Fits (b : Frame m V) (w : Weights m) (a : Frame m V) (v : Weights m) :=
  adapted b w a v 1

lemma fits_intro (h : Shift a v b w 1 0) (k : Shift b w a v 1 0) : Fits b w a v := ⟨h,k⟩

lemma fits_trans (h : Fits b w a v) (k : Fits a v c t) : Fits b w c t := by
  refine fits_intro ?_ ?_
  · simpa using k.1.mul h.1
  · simpa using h.2.mul k.2

lemma fits_symm (h : Fits b w a v) : Fits a v b w := by
  refine fits_intro ?_ h.1
  simpa using h.2

lemma fits_shift (h : Fits b w a v) (hx : Up b w X d) : Up a v X d := by
  simpa using (h.1.mul hx).mul h.2

lemma fits_move {g : (End ℂ V)ˣ} (h : Up b w g.val 0) :
    Fits b w (translateFrame b g) w := by
  have ha := moved b w g
  refine fits_intro ?_ ?_
  · simpa using ha.1.mul (upper_inv h)
  · simpa using h.mul ha.2

lemma fits_difference (h : Fits b w a v) :
    Up a v (degree b w - degree a v) 1 := by
  have h0 : Shift b w a v 1 0 := by simpa using h.2
  have e : Shift b w a v (degree b w - degree a v) 1 := by
    intro i j hn
    rw [LinearMap.sub_apply,map_sub,degree_coord,degree_apply,map_smul,smul_eq_mul] at hn
    have he : b.coord i (a j) ≠ 0 := by intro hz; simp only [hz,mul_zero,sub_self,ne_eq,not_true_eq_false] at hn
    have ht : w i ≠ v j := by intro hz; rw [hz,sub_self] at hn; exact hn rfl
    have := h0 i j he
    omega
  simpa using h.1.mul e

lemma conjugate_degree {g : (End ℂ V)ˣ} (he : X * g.val = g.val * degree b w) :
    degree (translateFrame b g) w = X := by
  apply (translateFrame b g).ext
  intro i
  rw [degree_apply]
  change (w i:ℂ) • g.val (b i) = X (g.val (b i))
  rw [← mul_apply_eq_comp,he,mul_apply_eq_comp,degree_apply,map_smul]


end GRHull
end
end SourceMove

section SourceResplit
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {J : Subgroup (End ℂ V)ˣ} {b a c : Frame m V} {w v r t : Weights m}
    {X Y : End ℂ V} {d : ℤ}

lemma both_commute (h : Up b w X 0) (k : Up b (-w) X 0) :
    degree b w * X = X * degree b w := by
  apply entry_ext b
  intro i j
  unfold entry
  rw [mul_apply_eq_comp,mul_apply_eq_comp,degree_coord,degree_apply,map_smul,map_smul,smul_eq_mul]
  by_cases e : b.coord i (X (b j)) = 0
  · rw [e,mul_zero,mul_zero]
  have he := h i j e
  have ht := k i j e
  simp only [Pi.neg_apply] at ht
  rw [show w i = w j by omega]

lemma lift_degree (hc : UnitClosed J) (P : Projector J) (hb : tor b w ∈ J)
    (hf : Fits b w c r) : Up c r (P.P (degree c r) - degree c r) 1 := by
  have diff := fits_difference hf
  have diff' : Up b w (degree b w - degree c r) 1 := fits_shift (fits_symm hf) diff
  have ha := fits_shift hf (project_shift P hb diff')
  rw [map_sub,P.fixed _ (degree_mem b w hc hb)] at ha
  have he := diff.minus ha
  rwa [sub_sub_sub_cancel_left] at he

lemma lift_other (P : Projector J) (ha : tor a v ∈ J) (hf : Fits a v c t) (r : Weights m) :
    Up c t (P.P (degree c r) - degree c r) 0 := by
  have hu := diag_up c r t
  exact (fits_shift hf (project_shift P ha (fits_shift (fits_symm hf) hu))).minus hu

lemma fits_self (b : Frame m V) (w : Weights m) : Fits b w b w :=
  fits_intro (one_up _ _) (one_up _ _)

lemma neg_tor (b : Frame m V) (w : Weights m) : tor b (-w) = (tor b w)⁻¹ := Units.ext rfl

variable [FiniteDimensional ℂ V]

theorem resplit (hc : UnitClosed J) (P : Projector J) (hb : tor b w ∈ J) (ha : tor a v ∈ J)
    (hf : Fits b w c r) (hk : Fits a v c t) :
    ∃ u : Frame m V, Fits b w u r ∧ Fits a v u t ∧ tor u r ∈ J ∧ tor u t ∈ J := by
  obtain ⟨g,eg,hg⟩ := adjust (lift_degree hc P hb hf)
  let c₁ := translateFrame c g
  have h1 : Fits b w c₁ r :=
    fits_trans hf (fits_move (hg r (lift_other P hb hf r)))
  have h2 : Fits a v c₁ t :=
    fits_trans hk (fits_move (hg t (lift_other P ha hk r)))
  have ht : tor c₁ r ∈ J := by
    apply tor_mem _ _ hc
    rw [show degree c₁ r = _ from conjugate_degree eg]
    exact P.mem _
  obtain ⟨q,eq,hq⟩ := adjust (lift_degree hc P ha h2)
  have up := hq r (lift_other P ht (fits_self _ _) t)
  have low : Up c₁ (-r) q.val 0 :=
    hq _ (lift_other P (show tor c₁ (-r) ∈ J by rw [neg_tor];exact J.inv_mem ht) (fits_self _ _) t)
  refine ⟨translateFrame c₁ q,fits_trans h1 (fits_move up),
    fits_trans h2 (fits_move (hq t (lift_other P ha h2 t))),?_,?_⟩
  · apply tor_mem _ _ hc
    rw [conjugate_degree (both_commute up low)]
    exact degree_mem _ _ hc ht
  · apply tor_mem _ _ hc
    rw [conjugate_degree eq]
    exact P.mem _


end GRHull
end
end SourceResplit

section SourceCommon
open Module GRPoint GRMirror ResearchSupport.Defs.Ramanujan.C3
noncomputable section
namespace GRHull
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ}
    {J : Subgroup (End ℂ V)ˣ}

lemma common_basis (b a : Frame m V) (w v : Weights m) :
    ∃ (c : Frame m V) (p q : Equiv.Perm (Fin m)), Fits b w c (w ∘ p) ∧ Fits a v c (v ∘ q) := by
  obtain ⟨c,p,q,hb,ha⟩ :=
    Conjectures.GeneralizedRamanujan.SimultaneousFlagBasis m V b a w v
  refine ⟨c,p,q,fits_intro ?_ ?_,fits_intro ?_ ?_⟩
  · simpa only [Shift,one_apply_eq_self,add_zero,Function.comp_apply] using hb.1
  · simpa only [Shift,one_apply_eq_self,add_zero,Function.comp_apply] using hb.2
  · simpa only [Shift,one_apply_eq_self,add_zero,Function.comp_apply] using ha.1
  · simpa only [Shift,one_apply_eq_self,add_zero,Function.comp_apply] using ha.2

theorem two_flags (hc : UnitClosed J) (red : ∀ H, normalPart H J → unipotentPart H → H = ⊥) :
    TwoFlags J m := by
  intro b a w v hb ha
  let _ := Module.Finite.of_basis b
  obtain ⟨P⟩ := projector hc red
  obtain ⟨c,p,q,hf,hk⟩ := common_basis b a w v
  obtain ⟨u,h₁,h₂,ht,hr⟩ := resplit hc P hb ha hf hk
  exact ⟨u,p,q,ht,hr,h₁,h₂⟩

variable {F : Type} [Field F] {B : MatrixFrame F m}
theorem neutral_flags (h : GeomReductive (neutral B)) : TwoFlags B.J m :=
  two_flags (GRMirror.closed_inside B.closed) (neutral_reduced h)

theorem parabolic_initial (h : GeomReductive (neutral B)) (hi : initial B.J B.J m) :
    ParabolicLaw B.G B.J := geometric_parabolic h (neutral_flags h) hi



end GRHull
end
end SourceCommon
namespace ResearchSupport.Defs.Ramanujan.C3
noncomputable section
open GroupModel Field
variable {F : Type} [Field F] {n : ℕ} {G : QuasiSplitModel F n}
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (I : PureInnerIndex G.group)
  (J : ∀ i : I.I, i ≠ I.neutral → InnerPresentation (I.rep i))
  (Λ : CenterLattice G.group k) [IsTopologicalGroup G.group.adelic]
  {m ℓ : ℕ} {B : MatrixFrame F m} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {π : G.group.adelic →* Module.End ℂ V} {e : V →ₗ[ℂ] ℂ}
  (hr : RationalEval k π e) (hc : CompactModuloCenter G k π e) (hu : Cuspidal G k π e)
  (hz : Λ.subgroup ≤ π.ker)

open GRPoint GRTrace WordComparison
variable (L : ∀ K : BundleLevel G.group.adelic, ∀ n,
    LegMaps (CuspidalBundle k I J Λ K.group) (absoluteGaloisGroup F) B.G B.J n)
    (red : GeomReductive (neutral B))
    (pos : GRHull.initial B.J B.J m)
    (hf : BundleFinite k I J Λ)
    (r : ∀ K, OperatorRelations (wordOperator (L K)) B.sub ι)
    (ha : ∀ K, SectorSupport B (L K)) (hi : ∀ K, TraceLegUnramified B (L K))
    (hπ : SmoothAdmissibleUnitary π) (hne : e ≠ 0) (hℓ : ringChar F ≠ ℓ)

include red pos hf r ha hi hπ hne hℓ in
theorem initial_spectrum :
    {E : ExcursionValues B.G B.J (absoluteGaloisGroup F) ℓ ι |
      OccurringValues k I J Λ hr hc hu hz (fun K => wordOperator (L K)) E} =
    GlobalLabel.values '' {s : GlobalLabel F ℓ ι B |
      AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s} :=
  full_spectrum k I J Λ hr hc hu hz _ (GRHull.neutral_split red) (reduce_groups (frame_closed B) (GRMirror.complete _) (GRHull.parabolic_initial red pos)) hf r
    (fun K => component_leg B _ (r K) (ha K))
    (fun K => inertia_leg B _ (hi K)) hπ hne hℓ

include red pos hf r ha hi hπ hne hℓ in
theorem initial_spectrum_nonempty (hg : GloballyGeneric G k π e)
    (K : BundleLevel G.group.adelic) :
    ∃ s : GlobalLabel F ℓ ι B, AppearsSomewhere k I J Λ hr hc hu hz (fun K => wordOperator (L K)) s := by
  obtain ⟨E,hE⟩ := generic_occurring k I J Λ hr hc hu hz (fun K => wordOperator (L K)) hf r hπ hg K
  obtain ⟨s,hs,_⟩ := Set.ext_iff.mp (leg_spectrum k I J Λ hr hc hu hz L (GRHull.neutral_split red) (GRMirror.complete _) (GRHull.parabolic_initial red pos) hf r ha hi hπ hne hℓ) E |>.mp hE
  exact ⟨s,hs⟩

end
end ResearchSupport.Defs.Ramanujan.C3
