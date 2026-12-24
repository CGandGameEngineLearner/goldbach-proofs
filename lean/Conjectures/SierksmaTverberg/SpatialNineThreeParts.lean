import Conjectures.SierksmaTverberg.SignedWeightTransportEngine
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Pigeonhole

/-!
# Nine labeled points and three parts in space

Work over the field of three elements on the space of colorings modulo
translation.  Rooted signed counts against balanced translation invariant
weights are unchanged by moving one point.  The face computation uses
the signed transport theorem's calibration and common ray lemmas.  An
open dense mixing argument lets us change the root between moves.

Evaluate products of differences on disjoint pairs by placing equal pairs
at the vertices of a tetrahedron, with the remaining point at its center.
For zero or two differences the moment vanishes.  For four it is nonzero.

Suppose there are fewer than eight unordered partitions.  Split nonzero
coefficients until there are seven terms.  Two of the nine labels differ
in at most four terms by signed agreement counting.  Contract that pair.
The remaining seven labels give vectors of coordinate sum zero in four
coordinates, with every disjoint triple of differences having nonzero
cubic moment.  A second contraction displays a square with its center.
The seven scalar parameters of this normal form yield just three shapes
up to permutations and translations.  All four coordinates are essential.

To rule out the remaining three coordinates use the distance bound,
the constant off-diagonal Gram entries and six tests of collinearity
on the common support of two differences.  The last tests follow from
the four-pair moments.  Small plane and distance tables are verified in
the kernel.  The mask traversal is proved to cover every possible row.

Background: the nine-point bound was previously established by Sungsoo Na
in a computer-assisted proof.  The calculation here instead uses contraction
of ternary moments. The use of balanced polynomial weights is related to
the counting approach of Lopez and Soberón, arXiv 2612.22686.
-/
open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

abbrev X := Free 3 2
abbrev J := Index 3 2
abbrev K := ZMod 3
abbrev V := Vectors J
abbrev Map9 := Config 3 2
abbrev Word := X → K

def chi (a : ℝ) : ℤ := if 0 < a then 1 else if a < 0 then -1 else 0

def index3 (v : V) : K :=
  if feasible v then (chi (aug v).det : K) else 0

def boundary (v : V) (z : J → ℝ) (i : X) : ℤ :=
  if hit v z i then chi (cofs v i) else 0

def wt (P : Map9) (q : Word) := index3 (cloud P q)

def Generic (P : Map9) := ∀ q : Word, calibrated (cloud P q)

lemma boundary_eq (v : V) (z : J → ℝ) (i : X) :
    (boundary v z i : ℝ) = face v z i := by
  unfold boundary face chi sgn
  split_ifs <;> simp

lemma boundary_congr (v w : V) (z : J → ℝ) (i : X)
    (h : ∀ j, j ≠ i → v j = w j) : boundary v z i = boundary w z i := by
  apply Int.cast_injective (α := ℝ)
  rw [boundary_eq,boundary_eq,face_congr _ _ _ _ h]

lemma index3_eq {v : V} {z : J → ℝ} (hc : calibrated v) (hr : regular v z) :
    index3 v = ∑ i, (boundary v z i : K) := by
  have h : (if feasible v then chi (aug v).det else (0:ℤ)) = ∑ i, boundary v z i := by
    apply Int.cast_injective (α := ℝ)
    rw [Int.cast_sum]
    simp only [boundary_eq,← face_sum,calibrated_flux hc hr]
    unfold chi sgn
    split_ifs <;> simp
  simpa only [index3,apply_ite,Int.cast_zero,Int.cast_sum] using congrArg (Int.cast (R := K)) h

lemma field3 (x : K) : x = 0 ∨ x = 1 ∨ x = -1 := by
  revert x
  decide

lemma neg2 (x : K) : -x - x = x := by revert x; decide

lemma sq1 {x : K} (h : x ≠ 0) : x*x = 1 := by
  rcases field3 x with rfl|rfl|rfl <;> simp_all

lemma three_sum : (∑ x : K, x) = 0 := by decide

def At (a : X) : Finset Word := univ.filter fun q => q a = 0

@[simp] lemma mem_at {a : X} {q : Word} : q ∈ At a ↔ q a = 0 := by simp [At]

def Balanced (W : Word → K) := ∀ q i, ∑ c : K, W (Function.update q i c) = 0

def Invariant (W : Word → K) := ∀ (q : Word) (c : K), W (fun i => q i + c) = W q

def moment (P : Map9) (W : Word → K) (a : X) := ∑ q ∈ At a, wt P q * W q

lemma cancel_coordinate (a i : X) (ha : a ≠ i) (u : Word → K)
    (hu : ∀ q, ∑ c : K, u (Function.update q i c) = 0) :
    ∑ q ∈ At a, u q = 0 := by
  let B := (At a).filter fun q => q i = 0
  let f := fun p : Word × K => Function.update p.1 i p.2
  rw [← sum_bij' (s := B ×ˢ (univ : Finset K)) (fun p _ => f p)
      (fun q _ => (Function.update q i 0,q i)) _ _ _ _ (fun _ _ => rfl :
        ∀ p (_ : p ∈ B ×ˢ (univ : Finset K)), u (f p) = u (f p))]
  · simp [sum_product,f,hu]
  · rintro ⟨q,c⟩ hp
    simpa [f,Function.update_of_ne ha] using (mem_at.mp (mem_filter.mp (mem_product.mp hp).1).1)
  · intro q hq
    simp [B,Function.update_of_ne ha,mem_at.mp hq]
  · rintro ⟨q,c⟩ hp
    have hq : q i = 0 := (mem_filter.mp (mem_product.mp hp).1).2
    simp [f,hq]
  · intro q _
    simp [f]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

open Matrix

def rot : Coeff J →ₗ[ℝ] Coeff J where
  toFun x := fun
    | none => x none
    | some (a,b) => (if b = 0 then 0 else x (some (a,0))) - x (some (a,1))
  map_add' x y := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    funext i
    rcases i with _|⟨a,b⟩
    · rfl
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split <;> ring

lemma rot_cube (x : Coeff J) : rot (rot (rot x)) = x := by
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  fin_cases b <;> simp [rot] <;> ring

def R : Sq J := LinearMap.toMatrix' rot

lemma det_rot : R.det = 1 := by
  have h : R * (R * R) = 1 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [one_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    simp only [R,LinearMap.toMatrix'_mulVec,rot_cube]
  have hd := congrArg Matrix.det h
  rw [det_mul,det_mul,det_one] at hd
  apply (Odd.pow_inj (show Odd 3 from ⟨1,rfl⟩)).mp
  simpa only [pow_succ,pow_zero,one_mul,mul_assoc,one_pow] using hd

lemma vec_rot (c : K) (b : Fin 2) : vec (k := 2) (c+1 : K) b =
    (if b = 0 then 0 else vec (k := 2) c 0) - vec (k := 2) c 1 := by
  have h : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  rcases h with rfl|rfl|rfl <;> fin_cases b <;> simp (disch := decide) only [SignedTV.vec,if_pos,if_neg] <;> norm_num

lemma rot_cloud (P : Map9) (q : Word) :
    aug (cloud P (fun i => (q i + 1 : K))) = R * aug (cloud P q) := by
  ext i j
  change _ = (R *ᵥ (fun i => aug (cloud P q) i j)) i
  rw [R,LinearMap.toMatrix'_mulVec]
  rcases i with _|⟨a,b⟩
  · rfl
  simp only [rot,LinearMap.coe_mk,AddHom.coe_mk,aug,cloud,tensor]
  rw [vec_rot,mul_sub,mul_ite,mul_zero]

lemma feasible_rot {P : Map9} {q : Word} (hf : feasible (cloud P q)) :
    feasible (cloud P (fun i => (q i + 1 : K))) := by
  obtain ⟨w,hw,h⟩ := hf
  refine ⟨w,hw,?_⟩
  rw [rot_cloud,← mulVec_mulVec,h,R,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [rot,unitCol]

lemma wt_rot (P : Map9) (q : Word) : wt P (fun i => q i + 1) = wt P q := by
  have h : feasible (cloud P (fun i => (q i + 1 : K))) ↔ feasible (cloud P q) := by
    refine ⟨fun a => ?_,feasible_rot (q := q)⟩
    have hb := feasible_rot (q := fun i => q i + 1 + 1) (feasible_rot (q := fun i => q i + 1) a)
    have he : (fun i => q i + 1 + 1 + 1) = q :=
      funext fun i => (show ∀ x : K, x + 1 + 1 + 1 = x by decide) (q i)
    rwa [he] at hb
  unfold wt index3
  rw [rot_cloud,Matrix.det_mul,det_rot,one_mul]
  simp only [h]

lemma wt_shift (P : Map9) (q : Word) (c : K) : wt P (fun i => q i + c) = wt P q := by
  rcases field3 c with rfl|rfl|rfl
  · simp
  · exact wt_rot _ _
  rw [show (-1 : K) = 1+1 by decide]
  simp only [← add_assoc]
  exact (wt_rot P (fun i => q i + 1)).trans (wt_rot _ _)

lemma root_change (P : Map9) {W : Word → K} (hW : Invariant W) (a b : X) :
    moment P W a = moment P W b := by
  let shift := fun c (q : Word) (i : X) => q i + -q c
  have hinv (j k : X) (q : Word) (hq : q ∈ At j) : shift j (shift k q) = q := by
    funext l
    simp [shift,mem_at.mp hq]
  refine sum_bij' (fun q _ => shift b q) (fun q _ => shift a q)
    (fun q _ => mem_at.mpr (add_neg_cancel _)) (fun q _ => mem_at.mpr (add_neg_cancel _))
    (fun q h => hinv a b q h) (fun q h => hinv b a q h) ?_
  intro q _
  exact ((congrArg₂ (· * ·) (wt_shift P q (-q b)) (hW q (-q b)))).symm

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma boundary_total (P : Map9) (hP : Generic P) {W : Word → K} (hW : Balanced W)
    (a : X) (z : J → ℝ) (hz : ∀ q : Word, regular (cloud P q) z) :
    moment P W a = ∑ q ∈ At a, (boundary (cloud P q) z a : K) * W q := by
  unfold moment wt
  simp only [fun q => index3_eq (hP q) (hz q),Finset.sum_mul]
  rw [sum_comm]
  apply sum_eq_single_of_mem a (mem_univ _)
  intro i _ h
  apply cancel_coordinate a i h.symm
  intro q
  have he (c : K) : boundary (cloud P (Function.update q i c)) z i =
      boundary (cloud P q) z i := by
    apply boundary_congr
    intro j hj
    exact congrArg (fun v : K => tensor (k := 2) (P j) v) (Function.update_of_ne hj c q)
  refine Eq.trans (b := ∑ c : K, (boundary (cloud P q) z i : K) * W (Function.update q i c)) ?_ ?_
  · exact sum_congr rfl fun c _ => congrArg (fun t : ℤ => (t : K) * W (Function.update q i c)) (he c)
  rw [← Finset.mul_sum,hW,mul_zero]

lemma move {P Q : Map9} (hP : Generic P) (hQ : Generic Q) {W : Word → K}
    (hW : Balanced W) (hI : Invariant W) (a i : X) (h : ∀ j, j ≠ i → P j = Q j) :
    moment P W a = moment Q W a := by
  obtain ⟨z,hz⟩ := common_ray (fun w : Bool × Word => cloud (if w.1 then P else Q) w.2)
  rw [root_change P hI a i,root_change Q hI a i,
    boundary_total P hP hW i z (fun q => hz (true,q)),
    boundary_total Q hQ hW i z (fun q => hz (false,q))]
  refine sum_congr rfl fun q _ => congrArg (fun u : ℤ => (u : K) * W q) ?_
  exact boundary_congr _ _ _ _ (fun j hj => by simp only [cloud,h j hj])

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma cont_cloud (q : Word) (i : X) (l : J) : Continuous (fun P : Map9 => cloud P q i l) := by
  unfold cloud tensor lift
  by_cases h : l.1.val < 3 <;> simp [h] <;> fun_prop

lemma open_generic : IsOpen {P | Generic P} := by
  let Δ := stdSimplex ℝ X
  letI : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ X)
  let bad (qi : Word × X) := {p : Map9 × ↥Δ |
      Tver.lin (cloud p.1 qi.1) p.2.val = 0 ∧ p.2.val qi.2 = 0}
  have cw (i : X) : Continuous fun p : Map9 × ↥Δ => p.2.val i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  have hc (qi) : IsClosed (bad qi) := by
    refine (isClosed_eq ?_ continuous_const).inter (isClosed_eq (cw qi.2) continuous_const)
    apply continuous_pi
    intro l
    simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    exact continuous_finsetSum _ fun i _ => (cw i).mul ((cont_cloud qi.1 i l).comp continuous_fst)
  suffices he : {P | Generic P} = ⋂ qi, (Prod.fst '' bad qi)ᶜ by
    rw [he]
    exact isOpen_iInter_of_finite fun qi => (isClosedMap_fst_of_compactSpace _ (hc qi)).isOpen_compl
  ext P
  rw [Set.mem_iInter]
  constructor
  · rintro (h : Generic P) ⟨q,i⟩ ⟨⟨Q,w⟩,⟨hw,hi⟩,rfl⟩
    exact (h q w ((solves_iff _ _).mpr ⟨w.property.1,w.property.2,hw⟩)).2 i |>.ne' <| hi
  intro h q
  apply calibrate
  intro w hw i
  obtain ⟨hw₀,hw₁,he⟩ := (solves_iff _ _).mp hw
  refine (hw₀ i).lt_of_ne fun hi => h (q,i) ?_
  exact ⟨(P,⟨w,hw₀,hw₁⟩),⟨he,hi.symm⟩,rfl⟩

def mix (s : Finset X) (p : Map9 × Map9) : Map9 :=
  fun i => if i ∈ s then p.2 i else p.1 i

lemma cont_mix (s : Finset X) : Continuous (mix s) := by
  apply continuous_pi
  intro i
  unfold mix
  by_cases h : i ∈ s <;> simp only [h,if_true,if_false] <;> fun_prop

lemma open_mix (s : Finset X) : IsOpenMap (mix s) := by
  let m (p : Map9 × Map9) := (mix s p,mix s p.swap)
  have hc : Continuous m := (cont_mix s).prodMk ((cont_mix s).comp continuous_swap)
  have hi : Function.Involutive m := by
    rintro ⟨P,Q⟩
    ext i j <;> by_cases h : i ∈ s <;> simp [m,mix,h]
  let e : (Map9 × Map9) ≃ₜ (Map9 × Map9) := ⟨hi.toPerm,hc,hc⟩
  exact isOpenMap_fst.comp e.isOpenMap

def ready (P : Map9) : Set Map9 := ⋂ s, {Q | Generic (mix s (P,Q))}

lemma ready_open (P : Map9) : IsOpen (ready P) :=
  isOpen_iInter_of_finite fun s => open_generic.preimage
    ((cont_mix s).comp (continuous_const.prodMk continuous_id))

lemma self_ready {P : Map9} (hP : Generic P) : P ∈ ready P := by
  apply Set.mem_iInter.mpr
  intro s
  change Generic (mix s (P,P))
  rwa [show mix s (P,P) = P from funext fun i => by simp [mix]]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma walk {P Q : Map9} (hr : Q ∈ ready P)
    {W : Word → K} (hw : Balanced W) (hi : Invariant W) (a : X) :
    moment P W a = moment Q W a := by
  have hg (s : Finset X) : Generic (mix s (P,Q)) := Set.mem_iInter.mp hr s
  have h (s : Finset X) : moment P W a = moment (mix s (P,Q)) W a := by
    induction s using Finset.induction_on with
    | empty => rw [show mix ∅ (P,Q) = P from funext fun i => by simp [mix]]
    | @insert i s _ ih =>
      refine ih.trans (move (hg _) (hg _) hw hi a i ?_)
      intro j hj
      simp [mix,hj]
  simpa only [show mix univ (P,Q) = Q from funext fun i => by simp [mix]] using h univ

lemma transport {P Q : Map9} (hP : Generic P) (hQ : Generic Q)
    {W : Word → K} (hw : Balanced W) (hi : Invariant W) (a : X) :
    moment P W a = moment Q W a := by
  have hd : Dense {P | Generic P} := dense_general (d := 3) (k := 2)
  have hm : Dense (⋂ s, mix s ⁻¹' {P | Generic P}) :=
    dense_iInter_of_isOpen (fun s => open_generic.preimage (cont_mix s))
      (fun s => hd.preimage (open_mix s))
  obtain ⟨⟨U,V⟩,hm,hu,hv⟩ := hm.exists_mem_open ((ready_open P).prod (ready_open Q))
    ⟨(P,Q),self_ready hP,self_ready hQ⟩
  have hvu : V ∈ ready U := Set.mem_iInter.mpr fun s => Set.mem_iInter.mp hm s
  exact (walk hu hw hi a).trans ((walk hvu hw hi a).trans (walk hv hw hi a).symm)

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

abbrev A := Fin 4
def x (i : A) (b : Fin 2) : X := some (i,b)

def center : Map9
  | none => 0
  | some (i,_) => fun j => (if i = j.castSucc then 1 else 0) -
      (if i = Fin.last 3 then 1 else 0)

def row (q : Word) (t : Coeff J) (b : Fin 2) (i : A) : ℝ :=
  ∑ j : Fin 2, t (x i j) * vec (k := 2) (q (x i j)) b

lemma center_coord (q : Word) (t : Coeff J) (b : Fin 2) (a : Fin 3) :
    Tver.lin (cloud center q) t (a.castSucc,b) =
    row q t b a.castSucc - row q t b (Fin.last 3) := by
  simp only [Tver.lin_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Fintype.sum_option,Fintype.sum_prod_type,cloud,tensor,lift,Fin.val_castSucc,
      dif_pos a.isLt,center,Pi.zero_apply,zero_mul,mul_zero,zero_add]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  simp [row,x,← ite_sum_zero]

lemma center_end (q : Word) (t : Coeff J) (b : Fin 2) :
    Tver.lin (cloud center q) t (Fin.last 3,b) =
    t none * vec (k := 2) (q none) b + ∑ i, row q t b i := by
  simp [Tver.lin_apply,Finset.sum_apply,Fintype.sum_option,Fintype.sum_prod_type,
    cloud,tensor,lift,row,x]

lemma row_eq (q : Word) (t : Coeff J) (h : Tver.lin (cloud center q) t = 0)
    (b : Fin 2) (i : A) :
    4 * row q t b i + t none * vec (k := 2) (q none) b = 0 := by
  have hu (j : A) : row q t b j = row q t b (Fin.last 3) := by
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => rw [← sub_eq_zero,← center_coord,h]; rfl
  have he := center_end q t b
  simp only [h,Pi.zero_apply,hu,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  rw [hu i]
  rw [add_comm]
  exact he.symm

lemma row_rule (a b : K) (u v w : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : ∀ i : Fin 2, 4 * (u * vec (k := 2) a i + v * vec (k := 2) b i) +
      w * vec (k := 2) 0 i = 0) :
    4 * u = w ∧ 4 * v = w ∧ (w ≠ 0 → (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by
  have h₀ := h 0
  have h₁ := h 1
  have ht : ∀ c : K, c = 0 ∨ c = 1 ∨ c = 2 := by decide
  rcases ht a with rfl|rfl|rfl <;> rcases ht b with rfl|rfl|rfl <;>
    simp (disch := decide) only [vec,if_pos,if_neg] at h₀ h₁ <;>
    refine ⟨by linarith,by linarith,fun hn => ?_⟩ <;>
    first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ | exfalso; apply hn; linarith

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def rainbow (q : Word) :=
  ∀ i : A, (q (x i 0) = 1 ∧ q (x i 1) = 2) ∨ (q (x i 0) = 2 ∧ q (x i 1) = 1)

lemma center_only {q : Word} {t : Coeff J} (h0 : q none = 0) (ht : solves (cloud center q) t) :
    rainbow q ∧ ∀ i, 0 < t i := by
  obtain ⟨hn,hs,he⟩ := (solves_iff _ _).mp ht
  have hh (i : A) := row_rule (q (x i 0)) (q (x i 1)) _ _ _ (hn (x i 0)) (hn (x i 1)) (hn none)
    (fun b => by
      have h := row_eq q t he b i
      unfold row at h
      rw [Fin.sum_univ_two,h0] at h
      exact h)
  have h4 (i : A) (j : Fin 2) : 4 * t (x i j) = t none := by
    fin_cases j
    · exact (hh i).1
    · exact (hh i).2.1
  have hp : 0 < t none := by
    refine (hn none).lt_of_ne fun h => ?_
    change (0 : ℝ) = t none at h
    have hz : t = 0 := by
      funext l
      rcases l with _|⟨i,j⟩
      · exact h.symm
      change t (x i j) = 0
      linarith [h4 i j]
    simp [hz] at hs
  refine ⟨fun i => (hh i).2.2 hp.ne',?_⟩
  rintro (_|⟨i,j⟩)
  · exact hp
  change 0 < t (x i j)
  linarith [h4 i j]

lemma solves_rot {P : Map9} {q : Word} {t : Coeff J} (ht : solves (cloud P q) t) :
    solves (cloud P (fun i => (q i + 1 : K))) t := by
  refine ⟨ht.1,?_⟩
  rw [rot_cloud,← Matrix.mulVec_mulVec,ht.2,R,LinearMap.toMatrix'_mulVec]
  funext i
  rcases i with _|⟨a,b⟩
  · rfl
  simp [rot,unitCol]

lemma center_generic : Generic center := by
  intro q
  apply calibrate
  intro t ht
  rcases field3 (q none) with h|h|h
  · exact (center_only h ht).2
  · refine (center_only (q := fun i => q i + 1 + 1) ?_
      (solves_rot (q := fun i => q i + 1) (solves_rot (q := q) ht))).2
    rw [h]; decide
  · refine (center_only (q := fun i => q i + 1) ?_ (solves_rot (q := q) ht)).2
    rw [h,neg_add_cancel]

def q₀ : Word
  | none => 0
  | some (_,j) => if j = 0 then 1 else 2

def t₀ : Coeff J
  | none => 1/3
  | some _ => 1/12

lemma t₀_solves : solves (cloud center q₀) t₀ := by
  rw [solves_iff]
  refine ⟨?_,?_,?_⟩
  · rintro (_|i) <;> norm_num [t₀]
  · rw [Fintype.sum_option]
    simp [t₀,J,Index]
    <;> norm_num
  funext ⟨a,b⟩
  induction a using Fin.lastCases with
  | last =>
    rw [center_end]
    have he (i : A) : row q₀ t₀ b i = -vec (k := 2) 0 b / 12 := by
      rw [row,Fin.sum_univ_two]
      fin_cases b <;> simp (disch := decide) only [x,t₀,q₀,vec,if_pos,if_neg] <;> norm_num
    simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,q₀,t₀,Pi.zero_apply]
    change (1/3 : ℝ) * vec (k := 2) 0 b + ((4:ℕ) : ℝ) * (-vec (k := 2) 0 b / 12) = 0
    ring
  | cast j =>
    rw [center_coord]
    exact sub_self _

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma solves_perm (v : V) (e : Equiv.Perm X) (t : Coeff J) :
    solves (v ∘ e) (t ∘ e) ↔ solves v t := by
  rw [solves_iff,solves_iff,show ∑ i, (t ∘ e) i = ∑ i, t i from Equiv.sum_comp e t,Tver.lin_apply,Tver.lin_apply]
  have he : ∑ i, (t ∘ e) i • (v ∘ e) i = ∑ i, t i • v i :=
    Equiv.sum_comp e (fun i => t i • v i)
  rw [he]
  exact and_congr_left' ⟨fun h i => by simpa using h (e.symm i),fun h i => h (e i)⟩

lemma gen_perm {P : Map9} (h : Generic P) (e : Equiv.Perm X) : Generic (P ∘ e) := by
  intro q
  apply calibrate
  intro t ht i
  let v := cloud P (fun j => q (e.symm j))
  have hv : v ∘ e = cloud (P ∘ e) q := by
    funext j
    simp [v,cloud]
  have hu : solves v (t ∘ e.symm) := (solves_perm v e _).mp (by
    rw [hv,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]; exact ht)
  simpa using (h _ _ hu).2 (e i)

def eps (e : Equiv.Perm X) : K := (↑(Equiv.Perm.sign e) : ℤ)

lemma eps_ne (e : Equiv.Perm X) : eps e ≠ 0 := by
  unfold eps
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h|h <;> rw [h] <;> simp

lemma chi_neg (a : ℝ) : chi (-a) = -chi a := by
  unfold chi
  split_ifs <;> first | norm_num; done | exfalso; linarith

lemma index_perm (v : V) (e : Equiv.Perm X) :
    index3 (v ∘ e) = eps e * index3 v := by
  have hf : feasible (v ∘ e) ↔ feasible v := by
    constructor
    · rintro ⟨t,ht⟩
      exact ⟨t ∘ e.symm,(solves_perm v e _).mp (by simpa [Function.comp_assoc] using ht)⟩
    · rintro ⟨t,ht⟩
      exact ⟨_,(solves_perm v e _).mpr ht⟩
  have he : aug (v ∘ e) = (aug v).submatrix id e := by
    ext i j
    cases i <;> rfl
  unfold index3 eps
  rw [he,Matrix.det_permute']
  by_cases h : feasible v
  · rw [if_pos h,if_pos (hf.mpr h)]
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h'|h' <;> rw [h'] <;> simp [chi_neg]
  rw [if_neg h,if_neg (mt hf.mp h),mul_zero]

lemma template (P : Map9) (hp : Generic P) {W : Word → K}
    (hw : Balanced W) (hi : Invariant W) (e : Equiv.Perm X) :
    moment P W none = eps e.symm * moment center (fun q => W (q ∘ e.symm)) none := by
  rw [transport hp (gen_perm center_generic e.symm) hw hi,
    root_change _ hi none (e none),moment,moment,Finset.mul_sum]
  symm
  refine sum_bij' (fun q _ => q ∘ e.symm) (fun q _ => q ∘ e) ?_ ?_ ?_ ?_ ?_
  · intro q h; simpa using h
  · intro q h; simpa using h
  · intro q _; simp [Function.comp_assoc]
  · intro q _; simp [Function.comp_assoc]
  intro q _
  rw [← mul_assoc]
  exact congrArg (fun k => k * W (q ∘ e.symm)) (index_perm (cloud center q) e.symm).symm

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def flip (i : A) : Equiv.Perm X := Equiv.swap (x i 0) (x i 1)

lemma flip_x (i : A) (j : Fin 2) : flip i (x i j) = x i (1-j) := by
  fin_cases j
  · exact Equiv.swap_apply_left _ _
  · exact Equiv.swap_apply_right _ _

lemma flip_ne {i k : A} (h : k ≠ i) (j : Fin 2) : flip i (x k j) = x k j :=
  Equiv.swap_apply_of_ne_of_ne (by simp [x,h]) (by simp [x,h])

lemma center_flip (i : A) (l : X) : center (flip i l) = center l := by
  rcases l with _|⟨k,j⟩
  · rfl
  change center (flip i (x k j)) = center (x k j)
  by_cases h : k = i
  · subst k; rw [flip_x]; rfl
  rw [flip_ne h]

lemma wt_flip (i : A) (q : Word) : wt center (q ∘ flip i) = - wt center q := by
  have he : cloud center (show Word from q ∘ flip i) = cloud center q ∘ flip i := by
    funext l; simp [cloud,center_flip]
  refine (congrArg index3 he).trans ((index_perm _ _).trans ?_)
  unfold wt
  rw [eps,flip,Equiv.Perm.sign_swap (by simp [x])]
  simp

lemma flip_zero (i : A) (W : Word → K) (h : ∀ q, W (q ∘ flip i) = W q) :
    moment center W none = 0 := by
  have he : -(moment center W none) = moment center W none := by
    unfold moment
    rw [← sum_neg_distrib]
    refine sum_bij' (fun q _ => q ∘ flip i) (fun q _ => q ∘ flip i)
      (fun q h => mem_at.mpr (show q none = 0 from mem_at.mp h)) (fun q h => mem_at.mpr (show q none = 0 from mem_at.mp h)) ?_ ?_ ?_
    · intro q _; funext l; simp [flip]
    · intro q _; funext l; simp [flip]
    intro q _
    rw [wt_flip,h,neg_mul]
  exact (neg2 (moment center W none)).symm.trans (sub_eq_zero.mpr he)

def choices (s : Finset A) : Word
  | none => 0
  | some (i,j) => if i ∈ s then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2)

lemma choices_insert {i : A} {s : Finset A} (hi : i ∉ s) :
    choices (insert i s) = choices s ∘ flip i := by
  funext l
  rcases l with _|⟨k,j⟩
  · rfl
  change choices (insert i s) (x k j) = choices s (flip i (x k j))
  by_cases h : k = i
  · subst k; rw [flip_x]
    fin_cases j <;> simp [choices,x,hi]
  rw [flip_ne h]
  simp [choices,x,h]

lemma choices_inj : Function.Injective choices := by
  intro s t he
  ext i
  have heq := congrFun he (x i 0)
  have h12 : (1:K) ≠ 2 := by decide
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
    simp_all only [x,choices,if_pos,if_neg,not_false_eq_true,eq_self,iff_true,iff_false,
      h12,Ne.symm h12,not_true_eq_false]

lemma represented {q : Word} (hq : q none = 0) (hr : rainbow q) : ∃ s, choices s = q := by
  refine ⟨univ.filter fun i => q (x i 0) = 2,?_⟩
  funext l
  rcases l with _|⟨k,j⟩
  · exact hq.symm
  have h12 : (1:K) ≠ 2 := by decide
  have h := hr k
  unfold x at *
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> fin_cases j <;> simp [choices,h₁,h₂,h12]

lemma expand_center (W : Word → K) :
    moment center W none = ∑ s, wt center (choices s) * W (choices s) := by
  rw [moment,← sum_image (f := fun q => wt center q * W q) choices_inj.injOn]
  symm
  refine sum_subset (image_subset_iff.mpr fun s _ => mem_at.mpr rfl) ?_
  intro q hq hn
  have hf : ¬feasible (cloud center q) := by
    rintro ⟨t,ht⟩
    obtain ⟨s,rfl⟩ := represented (mem_at.mp hq) (center_only (mem_at.mp hq) ht).1
    exact hn (mem_image_of_mem _ (mem_univ s))
  simp [wt,index3,hf]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def diff (e : Equiv.Perm X) (q : Word) (i : A) :=
  q (e (x i 0)) - q (e (x i 1))

def W (e : Equiv.Perm X) (s : Finset A) (q : Word) := ∏ i ∈ s, diff e q i

lemma W_inv (e : Equiv.Perm X) (s : Finset A) : Invariant (W e s) := by
  intro q c
  simp [W,diff]

lemma W_bal (e : Equiv.Perm X) (s : Finset A) : Balanced (W e s) := by
  intro q l
  have zero (a : K) : ∑ _ : K, a = 0 := by
    rw [sum_const,card_univ,nsmul_eq_mul,show Fintype.card K = 3 by decide]
    have h : ((3 : ℕ) : K) = 0 := by decide
    rw [h,zero_mul]
  by_cases h : ∃ i ∈ s, ∃ j, l = e (x i j)
  · obtain ⟨i,hi,j,rfl⟩ := h
    let b := ∏ k ∈ s.erase i, diff e q k
    have he (c : K) : W e s (Function.update q (e (x i j)) c) =
        diff e (Function.update q (e (x i j)) c) i * b := by
      rw [W,← mul_prod_erase _ _ hi]
      congr 1
      apply prod_congr rfl
      intro k hk
      have hn (a) : e (x k a) ≠ e (x i j) := by
        simp [x,(mem_erase.mp hk).1]
      simp [diff,Function.update_of_ne (hn _)]
    simp only [he,← Finset.sum_mul]
    have hn : e (x i 0) ≠ e (x i 1) := by simp [x]
    fin_cases j <;>
      simp only [Fin.zero_eta,Fin.reduceFinMk,diff,Function.update_self,Function.update_of_ne hn,
        Function.update_of_ne hn.symm,sum_sub_distrib,three_sum,zero,sub_zero,zero_sub,
        neg_zero,zero_mul]
    rw [sum_sub_distrib,three_sum,zero,sub_zero,zero_mul]
  have he (c : K) : W e s (Function.update q l c) = W e s q := by
    apply prod_congr rfl
    intro i hi
    have hn (j) : e (x i j) ≠ l := fun hh => h ⟨i,hi,j,hh.symm⟩
    simp [diff,Function.update_of_ne (hn _)]
  simp only [he,zero]

def ident : Equiv.Perm X := Equiv.refl _

lemma W_template (e : Equiv.Perm X) (s : Finset A) (q : Word) :
    W e s (q ∘ e.symm) = W ident s q := by simp [W,diff,ident]

lemma W_flip_ne {s : Finset A} {i : A} (hi : i ∉ s) (q : Word) :
    W ident s (q ∘ flip i) = W ident s q := by
  apply prod_congr rfl
  intro k hk
  have hn : k ≠ i := fun h => hi (h ▸ hk)
  simp [diff,ident,flip_ne hn]

lemma W_flip (i : A) (q : Word) :
    W ident univ (q ∘ flip i) = - W ident univ q := by
  have h := W_flip_ne (notMem_erase i univ) q
  unfold W at *
  rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase univ (diff ident q) (mem_univ i),h]
  simp [diff,ident,flip_x,← neg_mul,neg_sub]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma index_nonzero {v : V} (hc : calibrated v) (hf : feasible v) : index3 v ≠ 0 := by
  have hd := (hc hf.choose hf.choose_spec).1
  rw [index3,if_pos hf]
  have nz (r : ℝ) (hr : r ≠ 0) : (chi r : K) ≠ 0 := by
    rcases hr.lt_or_gt with h|h
    · simp [chi,h,not_lt.mpr h.le]
    simp [chi,h]
  exact nz _ hd

lemma first_nonzero : wt center q₀ ≠ 0 :=
  index_nonzero (center_generic q₀) ⟨_,t₀_solves⟩

lemma product_nonzero : W ident univ q₀ ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun i _ => ?_
  change (1:K) - 2 ≠ 0
  decide

lemma constant_product (s : Finset A) :
    wt center (choices s) * W ident univ (choices s) = wt center q₀ * W ident univ q₀ := by
  induction s using Finset.induction_on with
  | empty =>
    have he : choices ∅ = q₀ := by
      funext l
      rcases l with _|⟨i,j⟩ <;> simp [choices,q₀]
    rw [he]
  | @insert i s hi ih =>
    rw [choices_insert hi,wt_flip,W_flip,neg_mul_neg,ih]

lemma moment_four (P : Map9) (hp : Generic P) (e : Equiv.Perm X) :
    moment P (W e univ) none ≠ 0 := by
  rw [template P hp (W_bal _ _) (W_inv _ _) e]
  simp only [W_template,expand_center,constant_product,sum_const,card_univ,nsmul_eq_mul]
  apply mul_ne_zero (eps_ne _)
  exact mul_ne_zero (by rw [Fintype.card_finset,show Fintype.card A = 4 by decide]; decide)
    (mul_ne_zero first_nonzero product_nonzero)

lemma moment_partial (P : Map9) (hp : Generic P) (e : Equiv.Perm X)
    (s : Finset A) (i : A) (hi : i ∉ s) : moment P (W e s) none = 0 := by
  rw [template P hp (W_bal _ _) (W_inv _ _) e]
  simp only [W_template]
  rw [flip_zero i _ (W_flip_ne hi),mul_zero]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def fam (q : Word) := univ.image (part (d := 3) (k := 2) q)

lemma good_fam {P : Map9} {q : Word} (h : feasible (cloud P q)) :
    Tver.good 3 P (fam q) := by
  obtain ⟨y,hy⟩ := meets_parts h
  apply ((Tver.ordered_iff P (part (d := 3) (k := 2) q)).mp _).2
  refine ⟨?_,?_,fun i => ⟨q i,(mem_part _ _ _).mpr rfl⟩,y,hy⟩
  · intro a
    by_contra hn
    have h₀ := not_nonempty_iff_eq_empty.mp hn
    simpa [h₀] using hy a
  intro a b hab
  refine disjoint_left.mpr ?_
  intro i hi hj
  exact hab (((mem_part _ _ _).mp hi).symm.trans ((mem_part _ _ _).mp hj))

lemma same_class {q v : Word} (h : fam q = fam v) {i j : X} (he : q i = q j) : v i = v j := by
  have hb : part (d := 3) (k := 2) q (q j) ∈ fam v := h ▸ mem_image_of_mem _ (mem_univ _)
  obtain ⟨c,_,hc⟩ := mem_image.mp hb
  have h₁ : i ∈ part (d := 3) (k := 2) v c := hc.symm ▸ (mem_part _ _ _).mpr he
  have h₂ : j ∈ part (d := 3) (k := 2) v c := hc.symm ▸ (mem_part _ _ _).mpr rfl
  exact ((mem_part _ _ _).mp h₁).trans ((mem_part _ _ _).mp h₂).symm

lemma affine_same {q v : Word} (h : fam q = fam v) (hq : q none = 0) (hv : v none = 0) :
    v = q ∨ v = -q := by
  have h0 (i : X) : q i = 0 ↔ v i = 0 := by
    exact ⟨fun he => (same_class h (he.trans hq.symm)).trans hv,
           fun he => (same_class h.symm (he.trans hv.symm)).trans hq⟩
  by_cases hqv : v = q
  · exact Or.inl hqv
  right
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hqv
  have helper : ∀ a b c d : K,
      (a = 0 ↔ b = 0) → (c = 0 ↔ d = 0) → (a = c ↔ b = d) → b ≠ a → d = -c := by decide
  funext j
  exact helper (q i) (v i) (q j) (v j) (h0 i) (h0 j)
    ⟨same_class h,same_class h.symm⟩ hi

lemma even_W (e : Equiv.Perm X) {s : Finset A} (hs : Even s.card) (q : Word) :
    W e s (-q) = W e s q := by
  have he (i : A) : diff e (-q) i = -1 * diff e q i := by
    simp [diff]; ring
  simp only [W,he,prod_mul_distrib,prod_const,hs.neg_one_pow,one_mul]

def selected (P : Map9) : Finset Word := (At none).filter fun q : Word => feasible (cloud P q)
def pool (P : Map9) := (selected P).image fam
def coeff (P : Map9) (F : Tver.Family X) :=
  ∑ q ∈ selected P with fam q = F, wt P q

lemma pool_bound (P : Map9) : (pool P).card ≤ Tver.countT 3 P := by
  rw [Tver.count_fin]
  apply card_le_card
  intro F hF
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hF
  exact mem_filter.mpr ⟨mem_univ _,good_fam (mem_filter.mp hq).2⟩

def rep (P : Map9) (F : ↥(pool P)) := (mem_image.mp F.property).choose

lemma grouped (P : Map9) (e : Equiv.Perm X) {s : Finset A} (hs : Even s.card) :
    ∑ F : ↥(pool P), coeff P F.val * W e s (rep P F) = moment P (W e s) none := by
  let u := fun q => wt P q * W e s q
  have he : ∑ q ∈ selected P, u q = moment P (W e s) none := by
    apply sum_subset (filter_subset _ _)
    intro q hq hn
    have hf : ¬feasible (cloud P q) := fun hf => hn (mem_filter.mpr ⟨hq,hf⟩)
    simp [u,wt,index3,hf]
  rw [← he,← sum_fiberwise_of_maps_to (g := fam) (t := pool P)
    (fun q hq => mem_image_of_mem _ hq) u,← sum_coe_sort (pool P)]
  refine sum_congr rfl ?_
  intro F _
  rw [coeff,Finset.sum_mul]
  apply sum_congr rfl
  intro q hq
  have hr : rep P F ∈ selected P ∧ fam (rep P F) = F.val :=
    (mem_image.mp F.property).choose_spec
  obtain ⟨hq',h⟩ := mem_filter.mp hq
  unfold u
  have hrq := affine_same (h.trans hr.2.symm) (mem_at.mp (mem_filter.mp hq').1)
      (mem_at.mp (mem_filter.mp hr.1).1)
  rcases hrq with ht|ht <;> rw [ht] <;> try rw [even_W _ hs]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma realize {I B : Type} [Fintype B] {f g : I → B} (hf : Function.Injective f)
    (hg : Function.Injective g) : ∃ e : Equiv.Perm B, ∀ i, e (f i) = g i := by
  let t := (Equiv.ofInjective f hf).symm.trans (Equiv.ofInjective g hg)
  refine ⟨t.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem t (f i) (Set.mem_range_self i)]
  simp [t]

lemma four_slots {a b c d : X} (h : [a,b,c,d].Nodup) :
    ∃ e : Equiv.Perm X, e (x 0 0) = a ∧ e (x 0 1) = b ∧ e (x 1 0) = c ∧ e (x 1 1) = d := by
  have hd : [x 0 0,x 0 1,x 1 0,x 1 1].Nodup := by decide
  have h' := List.nodup_iff_injective_get.mp h
  obtain ⟨e,he⟩ := realize (List.nodup_iff_injective_get.mp hd) h'
  exact ⟨e,he ⟨0,by decide⟩,he ⟨1,by decide⟩,he ⟨2,by decide⟩,he ⟨3,by decide⟩⟩

lemma eight_slots {a b c d u v w z : X} (h : [a,b,c,d,u,v,w,z].Nodup) :
    ∃ e : Equiv.Perm X, e (x 0 0) = a ∧ e (x 0 1) = b ∧ e (x 1 0) = c ∧ e (x 1 1) = d ∧
      e (x 2 0) = u ∧ e (x 2 1) = v ∧ e (x 3 0) = w ∧ e (x 3 1) = z := by
  have hd : [x 0 0,x 0 1,x 1 0,x 1 1,x 2 0,x 2 1,x 3 0,x 3 1].Nodup := by decide
  have h' := List.nodup_iff_injective_get.mp h
  obtain ⟨e,he⟩ := realize (List.nodup_iff_injective_get.mp hd) h'
  exact ⟨e,he ⟨0,by decide⟩,he ⟨1,by decide⟩,he ⟨2,by decide⟩,he ⟨3,by decide⟩,
      he ⟨4,by decide⟩,he ⟨5,by decide⟩,he ⟨6,by decide⟩,he ⟨7,by decide⟩⟩

structure Law (μ : (Word → K) → K) : Prop where
  zero : μ (fun _ => 1) = 0
  two : ∀ {a b c d : X}, [a,b,c,d].Nodup → μ (fun q => (q a - q b)*(q c - q d)) = 0
  four : ∀ {a b c d u v w z : X}, [a,b,c,d,u,v,w,z].Nodup →
    μ (fun q => (q a - q b)*(q c - q d)*(q u - q v)*(q w - q z)) ≠ 0

def integrate {I : Type} [Fintype I] (s : I → K) (v : I → Word) (f : Word → K) : K :=
  ∑ i, s i * f (v i)

lemma moment_law {P : Map9} (hP : Generic P) :
    Law (integrate (fun F : ↥(pool P) => coeff P F.val) (rep P)) := by
  have he (e : Equiv.Perm X) (s : Finset A) (hs : Even s.card) :
      integrate (fun F : ↥(pool P) => coeff P F.val) (rep P) (W e s) = moment P (W e s) none :=
    grouped P e hs
  constructor
  · simpa [integrate,W] using (he ident ∅ (by decide)).trans (moment_partial P hP ident ∅ 0 (by decide))
  · intro a b c d h
    obtain ⟨e,ha,hb,hc,hd⟩ := four_slots h
    have hh := (he e {0,1} (by decide)).trans (moment_partial P hP e {0,1} 2 (by decide))
    simpa [integrate,W,diff,ha,hb,hc,hd] using hh
  · intro a b c d u v w z h
    obtain ⟨e,ha,hb,hc,hd,hu,hv,hw,hz⟩ := eight_slots h
    have hh : integrate (fun F : ↥(pool P) => coeff P F.val) (rep P) (W e univ) ≠ 0 := by
      rw [he e _ (by rw [card_univ]; decide)]
      exact moment_four P hP e
    simpa only [integrate,W,Fin.prod_univ_four,diff,ha,hb,hc,hd,hu,hv,hw,hz] using hh

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

abbrev B := Fin 7

structure Sparse where
  s : B → K
  v : B → Word
  nz : ∀ i, s i ≠ 0
  law : Law (integrate s v)

lemma Law.nonzero {I : Type} [Fintype I] {s : I → K} {v : I → Word}
    (h : Law (integrate s v)) : ∃ i, s i ≠ 0 := by
  have hd : [x 0 0,x 0 1,x 1 0,x 1 1,x 2 0,x 2 1,x 3 0,x 3 1].Nodup := by decide
  by_contra! he
  exact h.four hd (by simp [integrate,he])

lemma inflate (n : ℕ) {I : Type} [Fintype I] (s : I → K) (v : I → Word)
    (h : Law (integrate s v)) (hn : ∀ i, s i ≠ 0) (hc : Fintype.card I + n = 7) :
    Nonempty Sparse := by
  induction n generalizing I with
  | zero =>
    let e : B ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_fin]; omega)
    have he : integrate (s ∘ e) (v ∘ e) = integrate s v :=
      funext fun f => Equiv.sum_comp e (fun i => s i * f (v i))
    exact ⟨s ∘ e,v ∘ e,fun i => hn (e i),he.symm ▸ h⟩
  | succ n ih =>
    obtain ⟨j,_⟩ := h.nonzero
    let s' : Option I → K := Option.elim' (-s j) (fun i => if i = j then -s j else s i)
    let v' : Option I → Word := Option.elim' (v j) v
    have he : integrate s' v' = integrate s v := by
      funext f
      rw [integrate,Fintype.sum_option,integrate,← add_sum_erase _ _ (mem_univ j),
        ← add_sum_erase univ (fun i => s i * f (v i)) (mem_univ j),← add_assoc]
      congr 1
      · change -s j * f (v j) + (if j = j then -s j else s j) * f (v j) = s j * f (v j)
        rw [if_pos rfl,← add_mul,← sub_eq_add_neg,neg2]
      exact sum_congr rfl fun i hi => by simp [s',v',(mem_erase.mp hi).1]
    apply ih s' v' (he.symm ▸ h) _ (by rw [Fintype.card_option]; omega)
    rintro (_|i) <;> simp [s',hn]
    <;> split <;> simp [hn]

lemma pad {I : Type} [Fintype I] (s : I → K) (v : I → Word)
    (h : Law (integrate s v)) (hc : Fintype.card I ≤ 7) : Nonempty Sparse := by
  let T := univ.filter fun i => s i ≠ 0
  have he : integrate (fun i : ↥T => s i) (fun i => v i) = integrate s v := by
    funext f
    rw [integrate,integrate,sum_coe_sort T (fun i => s i * f (v i))]
    refine sum_subset (subset_univ _) ?_
    intro i _ hi
    simp [T] at hi
    rw [hi,zero_mul]
  have hT : T.card ≤ 7 := (card_le_univ _).trans hc
  exact inflate (7 - T.card) _ _ (he.symm ▸ h : Law (integrate (fun i : ↥T => s i) (fun i => v i)))
    (fun i => (mem_filter.mp i.property).2) (by rw [Fintype.card_coe]; omega)

lemma reduce_sparse {P : Map9} (hp : Generic P) (hc : Tver.countT 3 P < 8) : Nonempty Sparse :=
  pad _ _ (moment_law hp) (by rw [Fintype.card_coe]; exact (pool_bound P).trans (by omega))

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def collision (a b : K) : ℕ := if a = b then 1 else 0

def pairs (a b c d : K) := collision a b + collision a c + collision a d +
    collision b c + collision b d + collision c d

lemma one_pair (a b c d : K) : 1 ≤ pairs a b c d := by revert a b c d; decide

lemma pair_mod (a b c d : K) :
    (pairs a b c d : K) = -((a-b)*(c-d)+(a-c)*(b-d)) := by revert a b c d; decide

namespace Sparse

variable (T : Sparse)

def eqs (a b : X) := univ.filter fun i => T.v i a = T.v i b
def mask (a b : X) := univ.filter fun i => T.v i a ≠ T.v i b
def Far := ∀ a b, a ≠ b → (T.eqs a b).card ≤ 2

lemma count_mask (a b : X) : (T.eqs a b).card + (T.mask a b).card = 7 :=
  (card_filter_add_card_filter_not (s := univ) (fun i => T.v i a = T.v i b)).trans (by simp [B])

lemma sum_zero : ∑ i, T.s i = 0 := by simpa [integrate] using T.law.zero

lemma mod_zero {a b c d : X} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∑ i, T.s i * (pairs (T.v i a) (T.v i b) (T.v i c) (T.v i d) : K) = 0 := by
  have h₁ := T.law.two (a := a) (b := b) (c := c) (d := d) (by simp [*])
  have h₂ := T.law.two (a := a) (b := c) (c := b) (d := d) (by simp [*,hbc.symm])
  unfold integrate at h₁ h₂
  simp only [pair_mod,mul_neg,mul_add,sum_neg_distrib,sum_add_distrib,h₁,h₂,add_zero,neg_zero]

lemma sum_collide (a b : X) : ∑ i, collision (T.v i a) (T.v i b) = (T.eqs a b).card := by
  rw [eqs,card_filter]; rfl

def sizes (i : B) (z : K) := univ.filter fun a => T.v i a = z

lemma no_four (h : T.Far) (i : B) (z : K) : (T.sizes i z).card ≤ 3 := by
  by_contra! hbig
  obtain ⟨a,b,c,d,ha,hb,hc,hd,hab,hac,had,hbc,hbd,hcd⟩ := three_lt_card_iff.mp hbig
  let p := fun r => pairs (T.v r a) (T.v r b) (T.v r c) (T.v r d)
  have hp : p i = 6 := by
    simp only [sizes,mem_filter,mem_univ,true_and] at ha hb hc hd
    simp [p,pairs,collision,ha,hb,hc,hd]
  have htot : ∑ r, p r ≤ 12 := by
    simp only [p,pairs,sum_add_distrib,sum_collide]
    have := h _ _ hab
    have := h _ _ hac
    have := h _ _ had
    have := h _ _ hbc
    have := h _ _ hbd
    have := h _ _ hcd
    omega
  let t := (univ : Finset B).erase i
  have hc₀ : t.card = 6 := by simp [t,B]
  have he (r) (_ : r ∈ t) : 1 ≤ p r := one_pair _ _ _ _
  have hu := sum_le_sum he
  have hq := add_sum_erase univ p (mem_univ i)
  have ht : ∑ _ : B, (1:ℕ) = 7 := by simp [B]
  have hk : ∑ _ ∈ t, (1:ℕ) = 6 := by simp [hc₀]
  have hu' : ∑ _ ∈ t, (1:ℕ) = ∑ r ∈ t, p r := by unfold t at *; omega
  have hrest := (sum_eq_sum_iff_of_le he).mp hu'
  have hz : ∑ r, T.s r * (p r : K) = 0 := T.mod_zero hab hac had hbc hbd hcd
  have hn := T.sum_zero
  rw [← add_sum_erase _ _ (mem_univ i),hp,show ((6:ℕ) : K) = 0 by decide,mul_zero,zero_add] at hz
  rw [← add_sum_erase _ _ (mem_univ i)] at hn
  have hk' : ∑ r ∈ t, T.s r = 0 :=
    (sum_congr rfl (fun r hr => by rw [← hrest r hr,Nat.cast_one,mul_one] :
      ∀ r ∈ t, T.s r = T.s r * (p r : K))).trans hz
  exact T.nz i (by rw [show ∑ r ∈ t, T.s r = 0 from hk',add_zero] at hn; exact hn)

end Sparse

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Sparse
variable (T : Sparse)

lemma groups_three (h : T.Far) (i : B) (z : K) : (T.sizes i z).card = 3 := by
  have he : ∑ a, (T.sizes i a).card = 9 := by
    unfold sizes
    rw [sum_card_fiberwise_eq_card_filter]
    simp [X,Free,Index]
  have hc : (∑ _ : K, (3 : ℕ)) = 9 := by rw [sum_const,card_univ,show Fintype.card K = 3 by decide]; rfl
  exact (sum_eq_sum_iff_of_le (fun j _ => T.no_four h i j)).mp (he.trans hc.symm) z (mem_univ _)

def agree (a b : X) := ∑ i ∈ T.eqs a b, T.s i

lemma agree_symm (a b : X) : T.agree a b = T.agree b a := by
  simp only [agree,eqs,eq_comm (a := T.v _ a)]

lemma agree_self (a : X) : T.agree a a = 0 := by simp [agree,eqs,T.sum_zero]

lemma agree_cross {a b c d : X} (h : [a,b,c,d].Nodup) :
    T.agree a c - T.agree b c - (T.agree a d - T.agree b d) = 0 := by
  have he : ∀ u v w z : K, (if u = w then (1:K) else 0) - (if v = w then 1 else 0) -
      ((if u = z then 1 else 0) - (if v = z then 1 else 0)) = -((u-v)*(w-z)) := by decide
  have hx := T.law.two h
  unfold integrate at hx
  simp only [agree,eqs,sum_filter,← sum_sub_distrib]
  apply Eq.trans (b := -∑ i, T.s i * ((T.v i a-T.v i b)*(T.v i c-T.v i d))) _ (by rw [hx,neg_zero])
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [← mul_neg,← he]
  simp only [mul_sub,mul_ite,mul_one,mul_zero]

lemma agree_sum (h : T.Far) (a : X) : ∑ b, T.agree a b = 0 := by
  simp only [agree,eqs,sum_filter]
  rw [sum_comm]
  apply sum_eq_zero
  intro i _
  rw [← sum_filter,sum_const]
  have he : (univ.filter fun b => T.v i a = T.v i b) = T.sizes i (T.v i a) := by
    ext b; simp [sizes,eq_comm]
  rw [he,T.groups_three h,nsmul_eq_mul,show ((3:ℕ) : K) = 0 by decide,zero_mul]

lemma agree_sub {a b c : X} (h : T.Far) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    T.agree a c = T.agree b c := by
  let f := fun d => T.agree a d - T.agree b d
  have hs : ∑ d, f d = 0 := by simp only [f,sum_sub_distrib,T.agree_sum h,sub_zero]
  rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ _ (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),
    ← add_assoc] at hs
  have hf : f a + f b = 0 := by simp [f,T.agree_self,T.agree_symm b a]
  rw [hf,zero_add] at hs
  have he (d : X) (hd : d ∈ (univ.erase a).erase b) : f d = f c := by
    have h₁ := (mem_erase.mp hd).1.symm
    have h₂ := (mem_erase.mp (mem_erase.mp hd).2).1.symm
    by_cases he : d = c
    · rw [he]
    exact sub_eq_zero.mp (T.agree_cross (a := a) (b := b) (c := d) (d := c) (by simp [*]))
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hs
  have ht : ((univ.erase a).erase b).card = 7 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm,mem_univ b⟩),card_erase_of_mem (mem_univ _)]
    simp [X,Free,Index]
  rw [ht,show ((7:ℕ):K) = 1 by decide,one_mul] at hs
  exact sub_eq_zero.mp hs

lemma agree_zero (h : T.Far) {a b : X} (hab : a ≠ b) : T.agree a b = 0 := by
  have hs := T.agree_sum h b
  rw [← add_sum_erase _ _ (mem_univ b),T.agree_self,zero_add] at hs
  have he (d : X) (hd : d ∈ univ.erase b) : T.agree b d = T.agree a b := by
    rw [T.agree_symm]
    by_cases ht : d = a
    · rw [ht]
    exact T.agree_sub h ht (mem_erase.mp hd).1 hab
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul] at hs
  have ht : (univ.erase b).card = 8 := by simp [X,Free,Index]
  rw [ht] at hs
  exact (mul_eq_zero.mp hs).resolve_left (by decide)

end Sparse

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Sparse
variable (T : Sparse)
def positive (i : B) : ℕ := if T.s i = 1 then 1 else 0

lemma balanced_pair (h : T.Far) {a b : X} (hab : a ≠ b) :
    2 * ∑ i ∈ T.eqs a b, T.positive i = ∑ _i ∈ T.eqs a b, (1:ℕ) := by
  have he := T.agree_zero h hab
  unfold agree at he
  have ht := h _ _ hab
  rcases Nat.lt_or_eq_of_le ht with ha|ha
  · by_cases hh : (T.eqs a b).card = 0
    · simp [card_eq_zero.mp hh]
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (T.eqs a b).card = 1 by omega)
    rw [hi,sum_singleton] at he
    exact (T.nz i he).elim
  obtain ⟨i,j,hij,hs⟩ := card_eq_two.mp ha
  rw [hs,sum_pair hij] at he
  rw [hs,sum_pair hij,sum_pair hij]
  exact (show ∀ u v : K, u ≠ 0 → v ≠ 0 → u+v = 0 →
    2 * ((if u = 1 then (1 : ℕ) else 0) + (if v = 1 then 1 else 0)) = 1+1 by decide)
    _ _ (T.nz i) (T.nz j) he

lemma adjacency (h : T.Far) (a : X) (f : B → ℕ) :
    ∑ b ∈ univ.erase a, ∑ i ∈ T.eqs a b, f i = 2 * ∑ i, f i := by
  simp only [eqs,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter,sum_const,smul_eq_mul]
  have he : ((univ.erase a).filter fun b => T.v i a = T.v i b) = (T.sizes i (T.v i a)).erase a := by
    ext b; simp [sizes,and_assoc,eq_comm]
  rw [he,card_erase_of_mem (by simp [sizes]),T.groups_three h]

lemma close : ∃ a b : X, a ≠ b ∧ (T.mask a b).card ≤ 4 := by
  by_contra! hn
  have h : T.Far := by
    intro a b hab
    have := hn a b hab
    have := T.count_mask a b
    omega
  have he := sum_congr (s₁ := univ.erase (none : X)) rfl
      (fun b hb => T.balanced_pair h (mem_erase.mp hb).1.symm)
  rw [← Finset.mul_sum,T.adjacency h,T.adjacency h] at he
  simp [B] at he
  omega

end Sparse

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

abbrev Mat := B → A → K

def Δ (U : Mat) (a b : B) (j : A) := U a j - U b j

def tri (U : Mat) (a b c d e f : B) :=
  ∑ j, Δ U a b j * Δ U c d j * Δ U e f j

structure Valid (U : Mat) : Prop where
  plane : ∀ a b, ∑ j, Δ U a b j = 0
  cross : ∀ {a b c d e f : B}, [a,b,c,d,e,f].Nodup → tri U a b c d e f ≠ 0

structure Frame (T : Sparse) (p q : X) where
  ne : p ≠ q
  lab : B → X
  distinct : Function.Injective lab
  outP : ∀ i, p ≠ lab i
  outQ : ∀ i, q ≠ lab i
  col : A → B
  inj : Function.Injective col
  covered : ∀ r, r ∈ T.mask p q → ∃ j, col j = r

lemma pair_outside {I : Type} [Fintype I] [DecidableEq I] {u v : I} (huv : u ≠ v)
    {n : ℕ} (hn : Fintype.card I = n+2) :
    ∃ l : Fin n → I, Function.Injective l ∧ (∀ i, u ≠ l i) ∧ (∀ i, v ≠ l i) := by
  let s := (univ.erase u).erase v
  have hs : s.card = n := by
    unfold s
    rw [card_erase_of_mem (by simp [huv.symm]),card_erase_of_mem (mem_univ _),card_univ,hn]
    omega
  let e := (equivFinOfCardEq hs).symm
  refine ⟨fun i => (e i).val,Subtype.val_injective.comp e.injective,fun i =>
    (mem_erase.mp (mem_erase.mp (e i).property).2).1.symm,fun i =>
    (mem_erase.mp (e i).property).1.symm⟩

lemma Sparse.frame (T : Sparse) {p q : X} (hpq : p ≠ q) (hc : (T.mask p q).card ≤ 4) :
    Nonempty (Frame T p q) := by
  obtain ⟨l,hl,hu,hv⟩ := pair_outside (n := 7) hpq (by simp [X,Free,Index])
  obtain ⟨s,hs,he⟩ := exists_superset_card_eq hc (by simp [B])
  let e := (equivFinOfCardEq he).symm
  refine ⟨hpq,l,hl,hu,hv,fun i => (e i).val,Subtype.val_injective.comp e.injective,?_⟩
  intro r hr
  exact ⟨e.symm ⟨r,hs hr⟩,congrArg Subtype.val (e.apply_symm_apply _)⟩

namespace Frame
variable {T : Sparse} {p q : X} (F : Frame T p q)

def amp (r : B) := T.s r * (T.v r p - T.v r q)

def project (i : B) (j : A) := amp (T := T) (p := p) (q := q) (F.col j) * T.v (F.col j) (F.lab i)

lemma proj_diff (i k : B) (j : A) : Δ F.project i k j =
    T.s (F.col j) * (T.v (F.col j) p - T.v (F.col j) q) *
    (T.v (F.col j) (F.lab i) - T.v (F.col j) (F.lab k)) := by
  simp [Δ,project,amp,mul_sub]

lemma drop_silent (g : B → K) :
    ∑ j, T.s (F.col j) * (T.v (F.col j) p - T.v (F.col j) q) * g (F.col j) =
      ∑ r, T.s r * (T.v r p - T.v r q) * g r := by
  rw [← sum_image (f := fun r => T.s r * (T.v r p - T.v r q) * g r) F.inj.injOn]
  apply sum_subset (subset_univ _)
  intro i _ hi
  have h : T.v i p = T.v i q := by
    by_contra ht
    obtain ⟨j,hj⟩ := F.covered i (mem_filter.mpr ⟨mem_univ _,ht⟩)
    exact hi (mem_image.mpr ⟨j,mem_univ _,hj⟩)
  simp [h]

lemma valid : Valid F.project := by
  constructor
  · intro i k
    by_cases hik : i = k
    · simp [Δ,hik]
    have h := T.law.two (a := p) (b := q) (c := F.lab i) (d := F.lab k)
      (by simp [F.ne,F.outP,F.outQ,F.distinct.ne hik])
    simp only [proj_diff]
    rw [F.drop_silent (fun r => T.v r (F.lab i) - T.v r (F.lab k))]
    simpa only [integrate,mul_assoc] using h
  intro a b c d e f hn
  have hnd : [F.lab a,F.lab b,F.lab c,F.lab d,F.lab e,F.lab f].Nodup := hn.map F.distinct
  have h := T.law.four (a := p) (b := q) (c := F.lab a) (d := F.lab b)
    (u := F.lab c) (v := F.lab d) (w := F.lab e) (z := F.lab f)
    (by simp only [List.nodup_cons] at hnd ⊢; simp [F.ne,F.outP,F.outQ]; simpa using hnd)
  let g := fun r => (T.v r (F.lab a) - T.v r (F.lab b)) * (T.v r (F.lab c) - T.v r (F.lab d)) *
      (T.v r (F.lab e) - T.v r (F.lab f))
  have ht : tri F.project a b c d e f = ∑ r, T.s r * (T.v r p - T.v r q) * g r := by
    rw [tri,← F.drop_silent]
    refine sum_congr rfl fun j _ => ?_
    simp only [proj_diff,g]
    generalize T.s (F.col j) * (T.v (F.col j) p - T.v (F.col j) q) = k
    have hk : k*k*k = k := by revert k; decide
    linear_combination
      (T.v (F.col j) (F.lab a) - T.v (F.col j) (F.lab b)) *
      (T.v (F.col j) (F.lab c) - T.v (F.col j) (F.lab d)) *
      (T.v (F.col j) (F.lab e) - T.v (F.col j) (F.lab f)) * hk
  rw [ht]
  simpa only [integrate,g,mul_assoc] using h
end Frame

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Valid
variable {U : Mat} (H : Valid U)
include H

lemma inj : Function.Injective U := by
  intro a b hab
  by_contra hn
  obtain ⟨l,hl,ha,hb⟩ := pair_outside (n := 5) hn (by simp [B])
  have hx : [l 0,l 1,l 2,l 3].Nodup := List.Nodup.map hl
    (show ([0,1,2,3] : List (Fin 5)).Nodup by decide)
  have h : [a,b,l 0,l 1,l 2,l 3].Nodup := by
    simp only [List.nodup_cons] at hx ⊢
    simp [ha,hb,hn]
    simpa using hx
  exact H.cross h (by simp [tri,Δ,hab])

lemma agreement : ∃ a b : B, a ≠ b ∧ ∃ i j : A, i ≠ j ∧ U a i = U b i ∧ U a j = U b j := by
  by_contra! h
  obtain ⟨z,hz⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (fun a => U a 0) (n := 2) (by decide)
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := two_lt_card_iff.mp hz
  simp only [mem_filter,mem_univ,true_and] at ha hb hc
  obtain ⟨d,_,hd⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b,c} : Finset B).card < univ.card from lt_of_le_of_lt card_le_three (by simp [B]))
  simp only [mem_insert,mem_singleton,not_or] at hd
  have constancy (t : B) (ht : U t 0 = U a 0) (i j : A) (hi : i ≠ 0) (hj : j ≠ 0) :
      Δ U t a i = Δ U t a j := by
    by_cases he : t = a
    · simp [he,Δ]
    have hn (k : A) (hk : k ≠ 0) : Δ U t a k ≠ 0 :=
      sub_ne_zero.mpr (h t a he 0 k hk.symm ht)
    have hs := H.plane t a
    rw [Fin.sum_univ_four,show Δ U t a 0 = 0 from sub_eq_zero.mpr ht,zero_add] at hs
    have hl := (show ∀ l m r : K, l ≠ 0 → m ≠ 0 → r ≠ 0 → l+m+r = 0 → l = m ∧ l = r
       by decide) _ _ _ (hn 1 (by decide)) (hn 2 (by decide)) (hn 3 (by decide)) hs
    have aux (p : A) (hp : p ≠ 0) : Δ U t a 1 = Δ U t a p := by
      rcases (show ∀ r : A, r ≠ 0 → r = 1 ∨ r = 2 ∨ r = 3 by decide) p hp with rfl|rfl|rfl
      · rfl
      · exact hl.1
      · exact hl.2
    exact (aux i hi).symm.trans (aux j hj)
  have hh (i : A) (hi : i ≠ 0) : ∃ t, t ≠ d ∧ U t 0 = U a 0 ∧ U t i = U d i := by
    have ht := (show ∀ l m r s : K, l ≠ m → l ≠ r → m ≠ r → l = s ∨ m = s ∨ r = s by decide)
      _ _ _ (U d i) (h _ _ hab 0 i hi.symm (ha.trans hb.symm))
        (h _ _ hac 0 i hi.symm (ha.trans hc.symm)) (h _ _ hbc 0 i hi.symm (hb.trans hc.symm))
    rcases ht with ht|ht|ht
    · exact ⟨a,Ne.symm hd.1,rfl,ht⟩
    · exact ⟨b,Ne.symm hd.2.1,hb.trans ha.symm,ht⟩
    exact ⟨c,Ne.symm hd.2.2,hc.trans ha.symm,ht⟩
  have hn (i j : A) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j) : Δ U d a i ≠ Δ U d a j := by
    obtain ⟨t,ht,ht₀,he⟩ := hh i hi
    have hb := constancy t ht₀ i j hi hj
    unfold Δ at *
    rw [he] at hb
    exact fun he' => h t d ht i j hij he (sub_left_inj.mp (hb.symm.trans he'))
  have he := (show ∀ l m r : K, l ≠ m → l ≠ r → m ≠ r → l+m+r = 0 by decide)
      _ _ _ (hn 1 2 (by decide) (by decide) (by decide))
      (hn 1 3 (by decide) (by decide) (by decide)) (hn 2 3 (by decide) (by decide) (by decide))
  have hs := H.plane d a
  rw [Fin.sum_univ_four,add_assoc,add_assoc,← add_assoc (Δ U d a 1),he,add_zero] at hs
  obtain ⟨t,ht,ht₀,ht₁⟩ := hh 1 (by decide)
  exact h t d ht 0 1 (by decide) (ht₀.trans (sub_eq_zero.mp hs).symm) ht₁

end Valid

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

abbrev D := Fin 5
def dx : D → K := ![0,1,1,2,2]
def dy : D → K := ![0,1,2,1,2]

set_option synthInstance.maxSize 1024 in
lemma square (u v : D → K)
    (h : ∀ a b c d, [a,b,c,d].Nodup →
      (u a - u b)*(u c - u d) - (v a - v b)*(v c - v d) ≠ 0) :
    ∃ g : D → D, Function.Injective g ∧ ∀ i, u (g i) - u (g 0) = dx i ∧ v (g i) - v (g 0) = dy i := by
  obtain ⟨a,b,hab,he⟩ := Fintype.exists_ne_map_eq_of_card_lt u (by decide)
  obtain ⟨l,hl,ha,hb⟩ := pair_outside (n := 3) hab (by decide)
  have aux (i j : Fin 3) (hij : i ≠ j) : v a ≠ v b ∧ v (l i) ≠ v (l j) := by
    have hh := h a b (l i) (l j) (by simp [hab,ha,hb,hl.ne hij])
    simp [he,sub_eq_zero] at hh
    exact hh
  have hv := (aux 0 1 (by decide)).1
  have hi : Function.Injective (v ∘ l) := fun i j hh => by_contra fun hn => (aux _ _ hn).2 hh
  have hf := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hi,by decide⟩
  let f := Equiv.ofBijective _ hf
  let t := fun z => l (f.symm z)
  have ht (z) : v (t z) = z := f.apply_symm_apply z
  have ht' : Function.Injective t := hl.comp f.symm.injective
  have ha' (z) : a ≠ t z := ha _
  have hb' (z) : b ≠ t z := hb _
  obtain ⟨r,hra,hrb⟩ := (show ∀ x y : K, ∃ r, r ≠ x ∧ r ≠ y by decide) (v a) (v b)
  have hp : u a ≠ u (t (v a)) ∧ u b ≠ u (t r) := by
    have hh := h a (t (v a)) b (t r) (by simp [ha',hb',hab,(hb' _).symm,ht'.ne hra.symm])
    simpa [ht,sub_eq_zero] using hh
  have hq : u b ≠ u (t (v b)) ∧ u a ≠ u (t r) := by
    have hh := h b (t (v b)) a (t r) (by simp [ha',hb',hab.symm,(ha' _).symm,ht'.ne hrb.symm])
    simpa [ht,sub_eq_zero] using hh
  have hr : u a ≠ u (t (v a)) ∧ u (t (v a)) ≠ u (t r) := by
    have hh := h b (t (v b)) (t (v a)) (t r)
      (by simp [hb',ht'.ne hv.symm,ht'.ne hrb.symm,ht'.ne hra.symm])
    have h₀ : u b ≠ u (t (v b)) ∧ u (t (v a)) ≠ u (t r) := by simpa [ht,sub_eq_zero] using hh
    exact ⟨hp.1,h₀.2⟩
  have hs : u (t (v b)) ≠ u (t r) := by
    have hh := h a (t (v a)) (t (v b)) (t r)
      (by simp [ha',ht'.ne hv,ht'.ne hrb.symm,ht'.ne hra.symm])
    have h₀ : u a ≠ u (t (v a)) ∧ u (t (v b)) ≠ u (t r) := by simpa [ht,sub_eq_zero] using hh
    exact h₀.2
  have hu := (show ∀ x y z w : K, x ≠ y → x ≠ z → y ≠ w → z ≠ w → x ≠ w → y = z by decide)
    _ _ _ _ hr.1 (he.symm ▸ hq.1 : u a ≠ u (t (v b))) hr.2 hs hq.2
  have cover : ∀ x y z k : K, x ≠ y → x ≠ z → y ≠ z → k ≠ 0 → x-z = k ∨ y-z = k := by decide
  have hex (i : D) : ∃ j, u j - u (t r) = dx i ∧ v j - v (t r) = dy i := by
    by_cases hi : i = 0
    · exact ⟨t r,by rw [sub_self,hi]; rfl,by rw [sub_self,hi]; rfl⟩
    have hx := (show ∀ k, k ≠ 0 → dx k ≠ 0 ∧ dy k ≠ 0 by decide) i hi
    rcases cover _ _ _ _ hr.1 hq.2 hr.2 hx.1 with h₁|h₁ <;>
      rcases cover _ _ _ _ hv hra.symm hrb.symm hx.2 with h₂|h₂
    · exact ⟨a,h₁,by rw [ht,h₂]⟩
    · exact ⟨b,by rw [← he,h₁],by rw [ht,h₂]⟩
    · exact ⟨t (v a),h₁,by rw [ht,ht,h₂]⟩
    · exact ⟨t (v b),by rw [← hu,h₁],by rw [ht,ht,h₂]⟩
  choose g hg using hex
  refine ⟨g,?_,?_⟩
  · intro i j heq
    have hin : ∀ i j, dx i = dx j → dy i = dy j → i = j := by decide
    apply hin <;> simp only [← (hg i).1,← (hg i).2,← (hg j).1,← (hg j).2,heq]
  intro i
  have hx := sub_eq_zero.mp (show u (g 0) - u (t r) = 0 from (hg 0).1)
  have hy := sub_eq_zero.mp (show v (g 0) - v (t r) = 0 from (hg 0).2)
  rw [hx,hy]
  exact hg i

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def Fits (U V : Mat) :=
  ∃ (f : B → B) (e : Equiv.Perm A), Function.Injective f ∧
    ∀ i j, V i j = U (f i) (e j) - U (f 0) (e j)

lemma Fits.trans {U V G : Mat} (h : Fits U V) (k : Fits V G) : Fits U G := by
  obtain ⟨f,e,hf,he⟩ := h
  obtain ⟨g,d,hg,hd⟩ := k
  refine ⟨f ∘ g,d.trans e,hf.comp hg,?_⟩
  intro i j
  simp [hd,he]

def transform (U : Mat) (f : B → B) (e : Equiv.Perm A) : Mat :=
  fun i j => U (f i) (e j) - U (f 0) (e j)

lemma Fits.valid {U V : Mat} (h : Fits U V) (H : Valid U) : Valid V := by
  obtain ⟨f,e,hf,he⟩ := h
  have hp (a b j) : Δ V a b j = Δ U (f a) (f b) (e j) := by simp [Δ,he]
  constructor
  · intro a b
    simp only [hp]
    exact (Equiv.sum_comp e (Δ U (f a) (f b))).trans (H.plane _ _)
  intro a b c d m n hn
  have hh := H.cross (a := f a) (b := f b) (c := f c) (d := f d)
    (e := f m) (f := f n) (hn.map hf)
  unfold tri
  simp only [hp]
  exact (Equiv.sum_comp e (fun j => Δ U (f a) (f b) j * Δ U (f c) (f d) j *
    Δ U (f m) (f n) j)).trans_ne hh

lemma Valid.direction {U : Mat} (H : Valid U) :
    ∃ a b : B, a ≠ b ∧ ∃ e : Equiv.Perm A,
      Δ U a b (e 0) = 1 ∧ Δ U a b (e 1) = 2 ∧ Δ U a b (e 2) = 0 ∧ Δ U a b (e 3) = 0 := by
  obtain ⟨a,b,hab,i,j,hij,hi,hj⟩ := H.agreement
  have hg := List.nodup_iff_injective_get.mp (show [i,j].Nodup by simp [hij])
  obtain ⟨e,he⟩ := realize (List.nodup_iff_injective_get.mp (show ([2,3] : List A).Nodup by decide))
    hg
  have hi' : e 2 = i := he ⟨0,by decide⟩
  have hj' : e 3 = j := he ⟨1,by decide⟩
  have hu : Δ U a b (e 2) = 0 := by rw [hi']; exact sub_eq_zero.mpr hi
  have hv : Δ U a b (e 3) = 0 := by rw [hj']; exact sub_eq_zero.mpr hj
  have hs := (Equiv.sum_comp e (Δ U a b)).trans (H.plane _ _)
  rw [Fin.sum_univ_four,hu,hv,add_zero,add_zero] at hs
  have hn : Δ U a b (e 0) ≠ 0 := by
    intro ht
    rw [ht,zero_add] at hs
    apply hab
    apply H.inj
    funext l
    obtain ⟨k,rfl⟩ := e.surjective l
    apply sub_eq_zero.mp
    change Δ U a b (e k) = 0
    fin_cases k
    · exact ht
    · exact hs
    · exact hu
    · exact hv
  rcases (show ∀ t u : K, t+u = 0 → t ≠ 0 → (t = 1 ∧ u = 2) ∨ (t = 2 ∧ u = 1)
    by decide) _ _ hs hn with h|h
  · exact ⟨a,b,hab,e,h.1,h.2,hu,hv⟩
  exact ⟨a,b,hab,(Equiv.swap 0 1).trans e,h.2,h.1,hu,hv⟩

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def line (u v t : K) : A → K := ![u,v,t,-(u+v+t)]

def chart (c d e f g h k : K) : Mat :=
  ![line 0 0 0, line 1 1 c, line 1 2 d, line 2 1 e, line 2 2 f,
    line g h k, line (g-1) (h-2) k]

lemma line_eq {V : Mat} (hv : Valid V) (h0 : ∀ j, V 0 j = 0) (i : B) {u v t : K}
    (hu : V i 0 = u) (hw : V i 1 = v) (ht : V i 2 = t) :
    V i = line u v t := by
  have he := hv.plane i 0
  simp only [Δ,h0,sub_zero,Fin.sum_univ_four,hu,hw,ht] at he
  funext j
  fin_cases j
  · exact hu
  · exact hw
  · exact ht
  · exact eq_neg_of_add_eq_zero_right he

def stretch (l : D → B) (a b : B) (i : B) :=
  if h : i.val < 5 then l ⟨i.val,h⟩ else if i = 5 then a else b

lemma stretch_inj {l : D → B} (hl : Function.Injective l) {a b : B} (hab : a ≠ b)
    (ha : ∀ i, a ≠ l i) (hb : ∀ i, b ≠ l i) : Function.Injective (stretch l a b) := by
  intro i j he
  unfold stretch at he
  split_ifs at he
  · have h := hl he
    exact Fin.ext (congrArg (@Fin.val 5) h)
  all_goals first
    | exact (ha _ he).elim
    | exact (ha _ he.symm).elim
    | exact (hb _ he).elim
    | exact (hb _ he.symm).elim
    | exact (hab he).elim
    | exact (hab he.symm).elim
    | have ht : ∀ k : B, ¬k.val < 5 → k ≠ 5 → k = 6 := by decide
      grind

lemma Valid.normalize {U : Mat} (H : Valid U) : ∃ c d e f g h k, Fits U (chart c d e f g h k) := by
  obtain ⟨a,b,hab,σ,h₀,h₁,h₂,h₃⟩ := H.direction
  obtain ⟨l,hl,ha,hb⟩ := pair_outside (n := 5) hab (by decide)
  let u := fun i => U (l i) (σ 0)
  let v := fun i => U (l i) (σ 1)
  have hs (i j k m : D) (hn : [i,j,k,m].Nodup) :
      (u i - u j)*(u k - u m) - (v i - v j)*(v k - v m) ≠ 0 := by
    have hh : [a,b,l i,l j,l k,l m].Nodup := by
      have he : [l i,l j,l k,l m].Nodup := hn.map hl
      simp [hab,ha,hb]; simpa using he
    have ht := (Equiv.sum_comp σ (fun t => Δ U a b t * Δ U (l i) (l j) t * Δ U (l k) (l m) t)).trans_ne
      (H.cross hh)
    rw [Fin.sum_univ_four,h₀,h₁,h₂,h₃,show (2:K) = -1 by decide] at ht
    simpa only [u,v,Δ,one_mul,zero_mul,add_zero,neg_mul,sub_eq_add_neg] using ht
  obtain ⟨g,hg,hc⟩ := square u v hs
  let L := stretch (l ∘ g) a b
  let V := transform U L σ
  have hf : Fits U V := ⟨L,σ,stretch_inj (hl.comp hg) hab (fun _ => ha _) (fun _ => hb _),fun _ _ => rfl⟩
  have hv := hf.valid H
  have hz (j) : V 0 j = 0 := sub_self _
  have ht (j) : V 6 j = V 5 j - Δ U a b (σ j) := by
    change U b (σ j) - U (L 0) (σ j) = U a (σ j) - U (L 0) (σ j) - (U a (σ j) - U b (σ j))
    abel
  refine ⟨V 1 2,V 2 2,V 3 2,V 4 2,V 5 0,V 5 1,V 5 2,?_⟩
  have he : V = chart (V 1 2) (V 2 2) (V 3 2) (V 4 2) (V 5 0) (V 5 1) (V 5 2) := by
    funext i
    fin_cases i
    · exact line_eq hv hz _ (hz _) (hz _) (hz _)
    · exact line_eq hv hz 1 (hc 1).1 (hc 1).2 rfl
    · exact line_eq hv hz 2 (hc 2).1 (hc 2).2 rfl
    · exact line_eq hv hz 3 (hc 3).1 (hc 3).2 rfl
    · exact line_eq hv hz 4 (hc 4).1 (hc 4).2 rfl
    · exact line_eq hv hz 5 rfl rfl rfl
    · apply line_eq hv hz 6
      · rw [ht,h₀]
      · rw [ht,h₁]
      · rw [ht,h₂,sub_zero]
  rw [← he]
  exact hf

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def shapes : Fin 3 → Mat :=
  ![![![0,0,0,0],![0,0,2,1],![0,1,2,0],![1,0,0,2],![2,1,0,0],![1,1,2,2],![2,2,1,1]],
    ![![0,0,0,0],![0,0,1,2],![0,1,0,2],![2,0,1,0],![2,1,0,0],![1,2,2,1],![2,1,1,2]],
    ![![0,0,0,0],![0,0,2,1],![0,1,0,2],![1,2,0,0],![2,0,1,0],![1,2,2,1],![2,1,1,2]]]

def test (U : Mat) (a b c d e f : B) : Bool :=
  let t (j) := Δ U a b j * Δ U c d j * Δ U e f j
  decide (t 0 + t 1 + t 2 + t 3 ≠ 0)

lemma test_ok {U : Mat} (H : Valid U) {a b c d e f : B} (hn : [a,b,c,d,e,f].Nodup) :
    test U a b c d e f = true := by
  have ht := H.cross hn
  rw [tri,Fin.sum_univ_four] at ht
  exact decide_eq_true ht

def tests (U : Mat) := test U 1 2 3 6 4 5 &&
  test U 1 2 3 5 4 6 &&
  test U 0 5 1 6 2 4 &&
  test U 0 6 1 5 2 4 &&
  test U 0 1 2 5 3 6 &&
  test U 0 5 1 3 2 6 &&
  test U 0 2 1 5 3 6 &&
  test U 0 2 1 4 3 6 &&
  test U 1 3 2 6 4 5

lemma tests_ok {U : Mat} (H : Valid U) : tests U = true := by
  simp only [tests,Bool.and_eq_true]
  repeat' constructor
  all_goals exact test_ok H (by decide)

structure Change where
  n : Fin 3
  f : B → B
  p : A → A

def Change.accept (U : Mat) (c : Change) : Bool :=
  decide (∀ i j, shapes c.n i j = U (c.f i) (c.p j) - U (c.f 0) (c.p j)) &&
    decide (∀ i j, c.f i = c.f j → i = j) && decide (∀ i j, c.p i = c.p j → i = j)

lemma Change.ok {U : Mat} {c : Change} (hc : Change.accept U c = true) : Fits U (shapes c.n) := by
  simp only [Change.accept,Bool.and_eq_true,decide_eq_true_eq] at hc
  let e := Equiv.ofBijective c.p ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨fun _ _ => hc.2 _ _,rfl⟩)
  exact ⟨c.f,e,fun _ _ => hc.1.2 _ _,hc.1.1⟩

def changes : List Change :=
  [⟨0,![5,4,2,6,1,0,3],![1,2,3,0]⟩,
   ⟨2,![2,1,5,4,0,3,6],![0,2,1,3]⟩,
   ⟨0,![6,4,3,5,1,0,2],![0,2,3,1]⟩,
   ⟨0,![6,1,5,2,4,3,0],![3,0,1,2]⟩,
   ⟨0,![6,1,3,2,5,4,0],![1,0,3,2]⟩,
   ⟨2,![3,6,4,0,1,5,2],![0,1,3,2]⟩,
   ⟨0,![5,1,2,3,6,4,0],![0,1,3,2]⟩,
   ⟨0,![2,1,3,6,4,5,0],![3,0,1,2]⟩,
   ⟨2,![2,1,5,4,0,3,6],![0,3,1,2]⟩,
   ⟨0,![2,4,5,0,1,6,3],![1,2,3,0]⟩,
   ⟨2,![3,6,4,0,1,5,2],![0,1,2,3]⟩,
   ⟨0,![2,1,3,6,4,5,0],![2,0,1,3]⟩,
   ⟨0,![5,1,2,3,6,4,0],![0,1,2,3]⟩,
   ⟨0,![3,4,6,0,1,5,2],![0,2,3,1]⟩,
   ⟨0,![6,1,3,2,5,4,0],![1,0,2,3]⟩,
   ⟨0,![6,1,5,2,4,3,0],![2,0,1,3]⟩,
   ⟨2,![5,1,2,4,6,3,0],![0,2,1,3]⟩,
   ⟨2,![5,1,2,4,6,3,0],![0,3,1,2]⟩,
   ⟨2,![6,3,4,5,1,0,2],![0,1,3,2]⟩,
   ⟨1,![3,5,4,1,2,0,6],![0,1,2,3]⟩,
   ⟨0,![2,6,5,1,4,3,0],![2,0,3,1]⟩,
   ⟨0,![3,5,6,1,4,2,0],![3,1,2,0]⟩,
   ⟨2,![6,3,4,5,1,0,2],![0,1,2,3]⟩,
   ⟨0,![3,5,6,1,4,2,0],![2,1,3,0]⟩,
   ⟨0,![2,6,5,1,4,3,0],![3,0,2,1]⟩,
   ⟨1,![5,3,4,1,6,0,2],![0,1,2,3]⟩]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

set_option maxRecDepth 30000 in
set_option maxHeartbeats 30000000 in
lemma checked_shapes : ∀ c d e f g h k : K,
    tests (chart c d e f g h k) = true →
    changes.any (Change.accept (chart c d e f g h k)) = true := by
  decide +kernel

lemma Valid.shape {U : Mat} (H : Valid U) : ∃ n, Fits U (shapes n) := by
  obtain ⟨c,d,e,f,g,h,k,hf⟩ := H.normalize
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp (checked_shapes c d e f g h k (tests_ok (hf.valid H)))
  exact ⟨w.n,hf.trans (Change.ok hw)⟩

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma shapes_vary : ∀ n : Fin 3, ∀ j : A, ∃ i : B, shapes n i j ≠ 0 := by decide +kernel

namespace Frame
variable {T : Sparse} {p q : X} (F : Frame T p q)

def reorder (f : B → B) (hf : Function.Injective f) (e : Equiv.Perm A) : Frame T p q where
  ne := F.ne
  lab := F.lab ∘ f
  distinct := F.distinct.comp hf
  outP := fun i => F.outP _
  outQ := fun i => F.outQ _
  col := F.col ∘ e
  inj := F.inj.comp e.injective
  covered := by
    intro r hr
    obtain ⟨j,rfl⟩ := F.covered r hr
    exact ⟨e.symm j,by simp⟩

def Form (n : Fin 3) := ∀ i j, shapes n i j = Δ F.project i 0 j

lemma standardized (T : Sparse) {p q : X} (hp : p ≠ q) (h : (T.mask p q).card ≤ 4) :
    ∃ (F : Frame T p q) (n : Fin 3), F.Form n := by
  obtain ⟨G⟩ := T.frame hp h
  obtain ⟨n,f,e,hf,he⟩ := G.valid.shape
  exact ⟨G.reorder f hf e,n,he⟩

lemma active {n} (h : F.Form n) (j : A) : T.v (F.col j) p ≠ T.v (F.col j) q := by
  obtain ⟨i,hi⟩ := shapes_vary n j
  intro he
  exact hi (by rw [h,F.proj_diff,he,sub_self,mul_zero,zero_mul])

lemma covers {n} (h : F.Form n) : univ.image F.col = T.mask p q := by
  ext r
  constructor
  · intro hr
    obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    exact mem_filter.mpr ⟨mem_univ _,F.active h j⟩
  intro hr
  obtain ⟨j,hj⟩ := F.covered _ hr
  exact mem_image.mpr ⟨j,mem_univ _,hj⟩

end Frame

lemma Sparse.apart (T : Sparse) {p q : X} (hp : p ≠ q) : 4 ≤ (T.mask p q).card := by
  by_contra! h
  obtain ⟨F,n,hF⟩ := Frame.standardized T hp h.le
  rw [← F.covers hF,card_image_of_injective _ F.inj,card_univ,Fintype.card_fin] at h
  omega

abbrev C := Fin 3
abbrev Ymat := B → C → K

structure Roster {T : Sparse} {p q : X} (F : Frame T p q) where
  rem : C → B
  image : univ.image rem = (univ.image F.col)ᶜ
  inj : Function.Injective rem

namespace Frame
variable {T : Sparse} {p q : X} (F : Frame T p q)

def roster : Roster F := by
  let s := (univ.image F.col)ᶜ
  have hs : s.card = 3 := by
    rw [card_compl,card_image_of_injective _ F.inj,card_univ]
    simp [B,A]
  let g := (equivFinOfCardEq hs).symm
  refine ⟨fun j => (g j).val,?_,Subtype.val_injective.comp g.injective⟩
  ext i
  constructor
  · intro hi; obtain ⟨j,_,rfl⟩ := mem_image.mp hi; exact (g j).property
  intro hi
  exact mem_image.mpr ⟨g.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (g.apply_symm_apply _)⟩

end Frame

lemma Roster.total {T : Sparse} {p q : X} {F : Frame T p q} (r : Roster F)
    {M : Type} [AddCommMonoid M] (f : B → M) :
    (∑ i, f (F.col i)) + ∑ j, f (r.rem j) = ∑ i, f i := by
  rw [← sum_image (f := f) F.inj.injOn,← sum_image (f := f) r.inj.injOn,r.image,sum_add_sum_compl]

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

structure Spot where
  a : B
  b : B
  c : B
  d : B
  u : B
  v : B
  w : B

namespace Spot

def entries (m : Spot) := [m.a,m.b,m.c,m.d,m.u,m.v,m.w]
def factor (m : Spot) (y : B → K) := (y m.a - y m.b) * (y m.c - y m.d)
def flat (m : Spot) (y : B → K) := m.factor y * (y m.u + y m.v + y m.w)
def cost (m : Spot) (y : B → K) := m.factor y * (y m.u - y m.v) * (y m.u - y m.v)
def coeff3 (m : Spot) (y : B → K) (i j : B) := m.factor y * (y i - y j)

lemma same (m : Spot) (y : B → K) (h : m.flat y = 0) :
    m.coeff3 y m.u m.v = m.coeff3 y m.v m.w ∧
    m.coeff3 y m.u m.v = m.coeff3 y m.w m.u := by
  exact (show ∀ a u v w : K, a*(u+v+w) = 0 →
    a*(u-v) = a*(v-w) ∧ a*(u-v) = a*(w-u) by decide) _ _ _ _ h

lemma flat_shift (m : Spot) (y : B → K) {k z : K} (hk : k ≠ 0)
    (h : m.flat (fun i => k * (y i - z)) = 0) : m.flat y = 0 := by
  have hz := (show ∀ a : K, a+a+a = 0 by decide) z
  have he : m.flat (fun i => k * (y i - z)) = k * (k * (k * m.flat y)) := by
    unfold flat factor
    linear_combination -k^3 * (y m.a-y m.b) * (y m.c-y m.d) * hz
  rw [he] at h
  simpa only [mul_eq_zero,hk,false_or] using h

lemma cost_shift (m : Spot) (y : B → K) {k : K} (hk : k ≠ 0) (z : K) :
    m.cost (fun i => k * (y i - z)) = m.cost y := by
  have he : m.cost (fun i => k * (y i - z)) = (k*k)*(k*k)*m.cost y := by unfold cost factor; ring
  rw [he,sq1 hk,one_mul,one_mul]

end Spot

namespace Frame

variable {T : Sparse} {p q : X} (F : Frame T p q)

def orig (r : B) := T.v r ∘ F.lab

set_option synthInstance.maxSize 1024 in
lemma line_test (m : Spot) (hn : m.entries.Nodup) (hx : ∀ r, m.flat (F.orig r) = 0) :
    ∑ r, T.s r * m.cost (F.orig r) = 0 := by
  let val := fun x => ∑ r, T.s r * (m.coeff3 (F.orig r) m.u m.v * T.v r x)
  have he (i j : B) (a b : X)
      (hd : [F.lab m.a,F.lab m.b,F.lab m.c,F.lab m.d,F.lab i,F.lab j,a,b].Nodup)
      (hv : ∀ r, m.coeff3 (F.orig r) m.u m.v = m.coeff3 (F.orig r) i j) :
      val a ≠ val b := by
    apply sub_ne_zero.mp
    have hk := T.law.four hd
    unfold val
    simp only [hv,← sum_sub_distrib,← mul_sub]
    exact hk
  have hv : [F.lab m.a,F.lab m.b,F.lab m.c,F.lab m.d,F.lab m.u,F.lab m.v,F.lab m.w].Nodup :=
    hn.map F.distinct
  have hd : [p,q,F.lab m.a,F.lab m.b,F.lab m.c,F.lab m.d,F.lab m.u,F.lab m.v,F.lab m.w].Nodup := by
    simp [F.outP,F.outQ,F.ne]
    simpa using hv
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or] at hd
  have hpq := he m.u m.v p q (by simp; grind) (fun _ => rfl)
  have hu (r) := (m.same (F.orig r) (hx r)).1
  have hw (r) := (m.same (F.orig r) (hx r)).2
  have hup := he m.v m.w (F.lab m.u) p (by simp; grind) hu
  have huq := he m.v m.w (F.lab m.u) q (by simp; grind) hu
  have hvp := he m.w m.u (F.lab m.v) p (by simp; grind) hw
  have hvq := he m.w m.u (F.lab m.v) q (by simp; grind) hw
  have ht := (show ∀ a b u v : K, a ≠ b → u ≠ a → u ≠ b → v ≠ a → v ≠ b → u = v
     by decide) _ _ _ _ hpq hup huq hvp hvq
  exact (show ∑ r, T.s r * m.cost (F.orig r) = val (F.lab m.u) - val (F.lab m.v) by
    simp only [val,← sum_sub_distrib,← mul_sub]; rfl).trans (sub_eq_zero.mpr ht)

end Frame

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

abbrev D3 := C → K
def dist {I : Type} [Fintype I] (x y : I → K) := ∑ i, if x i = y i then 0 else (1 : ℕ)
def bil {I : Type} [Fintype I] (s x y : I → K) := ∑ i, s i * (x i * y i)

def fee {I : Type} [Fintype I] (m : Spot) (s : I → K) (U : B → I → K) :=
  ∑ i, s i * m.cost (fun j => U j i)

structure Extension (U : Mat) (a : A → K) (b : C → K) (Y : Ymat) : Prop where
  zn : ∀ i, a i ≠ 0
  zm : ∀ j, b j ≠ 0
  balance : (∑ i, a i) + ∑ j, b j = 0
  initial : ∀ j, Y 0 j = 0
  gap : ∀ i k, k < i → 4 ≤ dist (U i) (U k) + dist (Y i) (Y k)
  dot : ∀ i k, k < i → k ≠ 0 →
    bil a (U i) (U k) + bil b (Y i) (Y k) = bil a (U 2) (U 1) + bil b (Y 2) (Y 1)
  line : ∀ m : Spot, m.entries.Nodup →
    (∀ i, m.flat (fun j => U j i) = 0) → (∀ i, m.flat (fun j => Y j i) = 0) →
    fee m a U + fee m b Y = 0

namespace Frame
variable {T : Sparse} {p q : X} (F : Frame T p q)

def val (i : B) (r : B) := T.v r (F.lab i) - T.v r (F.lab 0)

lemma dot_fixed {i k : B} (hk : k < i) (hn : k ≠ 0) :
    bil T.s (F.val i) (F.val k) =
      ∑ r, T.s r * ((T.v r p - T.v r (F.lab 0)) * F.val 1 r) := by
  have hi : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hk)
  have hd := T.law.two (a := p) (b := F.lab i) (c := F.lab k) (d := F.lab 0)
    (by simp [F.outP,F.distinct.ne hk.ne',F.distinct.ne hi,F.distinct.ne hn])
  let v := fun r => T.v r p - T.v r (F.lab 0)
  calc
    _ = ∑ r, T.s r * (v r * F.val k r) := by
      symm
      apply sub_eq_zero.mp
      simp only [bil,val,v,← sum_sub_distrib,← mul_sub,← sub_mul,sub_sub_sub_cancel_right]
      exact hd
    _ = _ := by
      by_cases h : k = 1
      · subst k; rfl
      have h' := T.law.two (a := p) (b := F.lab 0) (c := F.lab k) (d := F.lab 1)
        (by simp [F.outP,F.distinct.ne hn.symm,F.distinct.ne (show (0:B) ≠ 1 by decide),F.distinct.ne h])
      apply sub_eq_zero.mp
      simp only [val,v,← sum_sub_distrib,← mul_sub,sub_sub_sub_cancel_right]
      exact h'

lemma far (i k : B) (h : k < i) : 4 ≤ dist (F.val i) (F.val k) := by
  have hd := T.apart (F.distinct.ne h.ne')
  rw [Sparse.mask,card_filter] at hd
  simpa only [dist,val,sub_left_inj,ne_eq,ite_not] using hd

def full (u : B → K) (i : B) (r : B) := u r * F.val i r

lemma scaled_dot {u : B → K} (hu : ∀ r, u r ≠ 0) (i k : B) :
    bil T.s (F.full u i) (F.full u k) = bil T.s (F.val i) (F.val k) := by
  refine sum_congr rfl fun r _ => ?_
  rw [full,full,mul_mul_mul_comm (u r),sq1 (hu _),one_mul]

lemma scaled_far {u : B → K} (hu : ∀ r, u r ≠ 0) (i k : B) (h : k < i) :
    4 ≤ dist (F.full u i) (F.full u k) := by
  unfold dist full
  simpa only [dist,mul_right_inj' (hu _)] using F.far i k h

lemma scaled_line {u : B → K} (hu : ∀ r, u r ≠ 0) (m : Spot) (hn : m.entries.Nodup)
    (hx : ∀ r, m.flat (fun i => F.full u i r) = 0) : fee m T.s (F.full u) = 0 := by
  refine Eq.trans ?_ (F.line_test m hn (fun r =>
    m.flat_shift (F.orig r) (k := u r) (z := T.v r (F.lab 0)) (hu r) (hx r)))
  exact sum_congr rfl fun r _ =>
    congrArg (T.s r * ·) (m.cost_shift (F.orig r) (hu r) (T.v r (F.lab 0)))

end Frame

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Frame
variable {T : Sparse} {p q : X} (F : Frame T p q)

def scale (r : B) : K :=
  if r ∈ T.mask p q then T.s r * (T.v r p - T.v r q)
  else if F.val 1 r ≠ 0 then F.val 1 r
  else if F.val 2 r ≠ 0 then F.val 2 r
  else 1

lemma scale_nz (r) : F.scale r ≠ 0 := by
  unfold scale
  split_ifs with h h₁ h₂
  · exact mul_ne_zero (T.nz _) (sub_ne_zero.mpr (mem_filter.mp h).2)
  · exact h₁
  · exact h₂
  exact one_ne_zero

lemma form_active {n : Fin 3} (h : F.Form n) (i : B) (j : A) :
    F.full F.scale i (F.col j) = shapes n i j := by
  have hc : F.col j ∈ T.mask p q := mem_filter.mpr ⟨mem_univ _,F.active h j⟩
  rw [full,scale,if_pos hc,h,F.proj_diff]; rfl

def extra (i : B) (j : C) := F.full F.scale i (F.roster.rem j)

lemma normalized {n : Fin 3} (h : F.Form n) (j : C) :
    F.extra 1 j ≠ 2 ∧ (F.extra 1 j = 0 → F.extra 2 j ≠ 2) := by
  have hs : F.roster.rem j ∉ T.mask p q := by
    rw [← F.covers h,← mem_compl,← F.roster.image]
    exact mem_image_of_mem _ (mem_univ _)
  simp only [extra,full,scale,if_neg hs]
  exact (show ∀ a b : K, let t := if a ≠ 0 then a else if b ≠ 0 then b else 1
    t*a ≠ 2 ∧ (t*a = 0 → t*b ≠ 2) by decide) _ _

lemma split_col {M : Type} [AddCommMonoid M] {n : Fin 3} (h : F.Form n)
    (f : K → (B → K) → M) :
    (∑ j, f (T.s (F.col j)) (fun i => shapes n i j)) +
      ∑ j, f (T.s (F.roster.rem j)) (fun i => F.extra i j) =
      ∑ r, f (T.s r) (fun i => F.full F.scale i r) := by
  rw [← F.roster.total]
  simp only [F.form_active h,extra]

lemma complete {n : Fin 3} (h : F.Form n) :
    Extension (shapes n) (T.s ∘ F.col) (T.s ∘ F.roster.rem) F.extra := by
  refine ⟨fun i => T.nz _,fun j => T.nz _,(F.roster.total T.s).trans T.sum_zero,?_,?_,?_,?_⟩
  · intro j; simp [extra,full,val]
  · intro i k hk
    exact (F.scaled_far F.scale_nz i k hk).trans_eq
      (F.split_col h (fun _ z => if z i = z k then 0 else (1:ℕ))).symm
  · intro i k hk hn
    have he (i k : B) := F.split_col h (fun r z => r * (z i * z k))
    exact (he i k).trans ((F.scaled_dot F.scale_nz i k).trans ((F.dot_fixed hk hn).trans
      ((F.dot_fixed (i := 2) (k := 1) (by decide) (by decide)).symm.trans
        ((F.scaled_dot F.scale_nz 2 1).symm.trans (he 2 1).symm))))
  intro m hn hu hv
  apply (F.split_col h (fun r z => r * m.cost z)).trans
  apply F.scaled_line F.scale_nz m hn
  intro r
  by_cases hr : r ∈ univ.image F.col
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hr
    simpa only [F.form_active h] using (show m.flat (fun i => shapes n i j) = 0 from hu j)
  have hr' : r ∈ univ.image F.roster.rem := by rw [F.roster.image,mem_compl]; exact hr
  obtain ⟨j,_,rfl⟩ := mem_image.mp hr'
  exact hv j

end Frame

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

def key (t u v : K) := 27 - (9*t.val + 3*u.val + v.val)

structure Ordered (a : A → K) (b : D3) (Y : Ymat) : Prop where
  first : a 0 = 1
  small : ∀ j, Y 1 j ≠ 2 ∧ (Y 1 j = 0 → Y 2 j ≠ 2)
  sorted : Monotone (fun j => key (b j) (Y 1 j) (Y 2 j))

lemma Extension.reorder {U a b Y} (h : Extension U a b Y) {x : K} (hx : x ≠ 0)
    (e : Equiv.Perm C) :
    Extension U (fun i => x * a i) (fun j => x * b (e j)) (fun i j => Y i (e j)) := by
  refine ⟨fun i => mul_ne_zero hx (h.zn i),fun j => mul_ne_zero hx (h.zm _),
    ?_,fun j => h.initial _,?_,?_,?_⟩
  · rw [← Finset.mul_sum,← Finset.mul_sum,Equiv.sum_comp,← mul_add,h.balance,mul_zero]
  · intro i k hk
    have he := Equiv.sum_comp e (fun j => if Y i j = Y k j then 0 else (1:ℕ))
    exact (h.gap i k hk).trans_eq (congrArg (dist (U i) (U k) + ·) he.symm)
  · have hb (i k : B) :
        bil (fun i => x * a i) (U i) (U k) +
          bil (fun j => x * b (e j)) (fun j => Y i (e j)) (fun j => Y k (e j)) =
          x * (bil a (U i) (U k) + bil b (Y i) (Y k)) := by
      simp only [bil,mul_assoc,← Finset.mul_sum,← mul_add]
      rw [Equiv.sum_comp e (fun j => b j * (Y i j * Y k j))]
    intro i k hk hn
    rw [hb,hb,h.dot _ _ hk hn]
  intro m hn hu hv
  have hy (i : C) : m.flat (fun j => Y j i) = 0 := by
    obtain ⟨l,rfl⟩ := e.surjective i
    exact hv l
  have hz := h.line m hn hu hy
  simp only [fee,mul_assoc,← Finset.mul_sum,← mul_add]
  rw [Equiv.sum_comp e (fun j => b j * m.cost (fun i => Y i j))]
  exact (congrArg (x * ·) hz).trans (mul_zero _)

lemma Sparse.complete (T : Sparse) :
    ∃ n a b Y, Extension (shapes n) a b Y ∧ Ordered a b Y := by
  obtain ⟨p,q,hp,hq⟩ := T.close
  obtain ⟨F,n,h⟩ := Frame.standardized T hp hq
  let a := T.s (F.col 0)
  let w := fun j => key (a * T.s (F.roster.rem j)) (F.extra 1 j) (F.extra 2 j)
  exact ⟨n,_,_,_,(F.complete h).reorder (T.nz (F.col 0)) (Tuple.sort w),
    sq1 (T.nz _),fun j => F.normalized h _,Tuple.monotone_sort w⟩

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Check

def encode (u : D3) := (u 0).val + 3 * (u 1).val + 9 * (u 2).val

def decode (n : ℕ) : D3 := ![(n : K),((n / 3 : ℕ) : K),((n / 9 : ℕ) : K)]

lemma codec (u : D3) : decode (encode u) = u ∧ encode u < 27 := by
  have he : ∀ a b c : K, let y : D3 := ![a,b,c]
    (∀ i, decode (encode y) i = y i) ∧ encode y < 27 := by decide +kernel
  have ht : (![u 0,u 1,u 2] : D3) = u := by funext i; fin_cases i <;> rfl
  specialize he (u 0) (u 1) (u 2)
  rw [ht] at he
  exact ⟨funext he.1,he.2⟩

def lookup (table i : ℕ) := (table >>> (27 * i)) % 134217728

/- Plane slices in the ternary cube. Bit j in slice (m+27t) records
   the equation that the dot product of rows m and j equals t. -/
def planeTab : ℕ :=
  0x151430a3144519c0038e119113142942541c01f812424a49244992003fe00509521511312300fc01c445186250c28a8071c7009324491252524ff800010a85429188c460e0703831188c4542a15381c0e0249249292492480000001430a2a4451862038e381113123142548501f803824a4a48499224bfe0000429425446444c43803f00c51146151430ae001c709224c92484949003fe002a150a8623118b81c0e0231188c8542a14381c0e2492492249249200000010a2a2851862888e3800731232225485287803803a4a4849922489200007fca90a509891911e00e00e8c314461454508e38007922489292921240000ffa8542a188c4622070381e231188a8542a10381c0e4924924924924fffffff

def plane (u : D3) (t : K) := lookup planeTab (encode u + 27*t.val)

/- Hamming distances of at least two, then of at least one. -/
def distTab : ℕ :=
  0x1ffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffdffffffc1b7fbfc5b7fbf8db7fbf61f7fbf45f7fbf0df7fbb63f7fbb47f7fbb0ff7f9fe1b7fdfc5b7fdf8db7fdf61f7fdf45f7fdf0df7fdb63f7fdb47f7fdb0ff3fdfe1bbfdfc5bbfdf8dbbfdf61fbfdf45fbfdf0dfbfdb63fbfdb47fbfdb0

def fences (u : D3) (d : ℕ) : ℕ :=
  if d ≥ 4 then 134217727 else lookup distTab (encode u + (if d = 3 then 27 else 0))

def inner3 (u v : D3) := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma plane_hit (u v : D3) : (plane u (inner3 u v)).testBit (encode v) = true := by
  have h : ∀ i j : Fin 27, (plane (decode i.val) (inner3 (decode i.val) (decode j.val))).testBit
      j.val = true := by decide +kernel
  simpa only [(codec u).1,(codec v).1] using h ⟨_,(codec u).2⟩ ⟨_,(codec v).2⟩

def d3 (u v : D3) : ℕ := (if u 0 = v 0 then 0 else 1) + (if u 1 = v 1 then 0 else 1) +
  (if u 2 = v 2 then 0 else 1)

lemma fences_hit (u v : D3) (d : ℕ) (hd : 4 ≤ d + dist v u) :
    (fences u d).testBit (encode v) = true := by
  have h : ∀ i j : Fin 27, let x := decode i.val; let y := decode j.val
      (2 ≤ d3 y x → (lookup distTab (encode x)).testBit j.val = true) ∧
      (1 ≤ d3 y x → (lookup distTab (encode x + 27)).testBit j.val = true) ∧
      (134217727:ℕ).testBit j.val = true := by decide +kernel
  have h' := h ⟨_,(codec u).2⟩ ⟨_,(codec v).2⟩
  simp only [(codec u).1,(codec v).1] at h'
  have he : dist v u = d3 v u := Fin.sum_univ_three _
  rw [he] at hd
  unfold fences
  split_ifs <;> first | exact h'.2.2 | exact h'.2.1 (by omega) | exact h'.1 (by omega)

end Check

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Check

def sweep : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, m, _ => m == 0
  | n+1, m, f =>
    if m == 0 then true else f m.log2 && sweep n (m ^^^ (2^m.log2)) f

lemma swept (n m : ℕ) (f : ℕ → Bool) (hf : sweep n m f = true)
    {i : ℕ} (hi : m.testBit i = true) : f i = true := by
  induction n generalizing m with
  | zero =>
    simp [sweep] at hf
    simp [hf] at hi
  | succ n ih =>
    by_cases h : m = 0
    · simp [h] at hi
    simp only [sweep,beq_iff_eq,h,if_false,Bool.and_eq_true] at hf
    by_cases he : m.log2 = i
    · rw [← he]; exact hf.1
    exact ih _ hf.2 (by rw [Nat.testBit_xor,Nat.testBit_two_pow,hi,decide_eq_false he]; rfl)

def each (m : ℕ) (f : D3 → Bool) := sweep 27 m (fun n => f (decode n))

lemma each_ok {m : ℕ} {f : D3 → Bool} (hf : each m f = true) {v : D3}
    (hi : m.testBit (encode v) = true) : f v = true := by
  simpa only [(codec v).1] using swept 27 m (fun n => f (decode n)) hf hi

structure Case where
  n : Fin 3
  a : A → K
  b : D3

def metric (c : Case) (i j : B) := dist (shapes c.n i) (shapes c.n j)
def shift (c : Case) (i j : B) := bil c.a (shapes c.n i) (shapes c.n j)

def gram (c : Case) (v u : D3) := shift c 2 1 + bil c.b u v
def step (c : Case) (s : K) (i j : B) (v : D3) :=
  fences v (metric c i j) &&& plane (fun r => c.b r * v r) (s - shift c i j)

def start (c : Case) (s : K) (i : B) (v w : D3) :=
  fences 0 (metric c i 0) &&& step c s i 1 v &&& step c s i 2 w

lemma step_hit {c : Case} {Y : Ymat} (h : Extension (shapes c.n) c.a c.b Y)
    {i j : B} (hij : j < i) (hj : j ≠ 0) :
    (step c (gram c (Y 1) (Y 2)) i j (Y j)).testBit (encode (Y i)) = true := by
  rw [step,Nat.testBit_and,Bool.and_eq_true]
  refine ⟨fences_hit _ _ _ (h.gap i j hij),?_⟩
  have he : gram c (Y 1) (Y 2) - shift c i j = inner3 (fun r => c.b r * Y j r) (Y i) := by
    rw [gram,shift,← h.dot i j hij hj,shift,add_sub_cancel_left]
    rw [bil,Fin.sum_univ_three,inner3]
    ring
  rw [he]; exact plane_hit _ _

lemma start_hit {c : Case} {Y : Ymat} (h : Extension (shapes c.n) c.a c.b Y)
    {i : B} (hi : 2 < i) :
    (start c (gram c (Y 1) (Y 2)) i (Y 1) (Y 2)).testBit (encode (Y i)) = true := by
  rw [start,Nat.testBit_and,Nat.testBit_and,Bool.and_eq_true,Bool.and_eq_true]
  have he : Y 0 = 0 := funext h.initial
  refine ⟨⟨?_,step_hit h (lt_trans (by decide : (1:B) < 2) hi) (by decide)⟩,step_hit h hi (by decide)⟩
  have ht := h.gap i 0 (lt_trans (by decide : (0:B) < 2) hi)
  rw [he] at ht
  exact fences_hit _ _ _ ht

end Check

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Check

def spots : List Spot :=
  [⟨1,2,3,4,0,5,6⟩,
   ⟨0,1,4,5,2,3,6⟩,
   ⟨0,1,3,6,2,4,5⟩,
   ⟨0,5,2,4,1,3,6⟩,
   ⟨1,4,2,3,0,5,6⟩,
   ⟨0,6,1,5,2,3,4⟩]

lemma sound_spots : ∀ m ∈ spots, m.entries.Nodup := by
  simp only [spots,List.mem_cons,List.not_mem_nil,or_false]
  rintro m (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide

def caught (c : Case) (Y : Ymat) (m : Spot) : Bool :=
  decide (∀ i, m.flat (fun j => shapes c.n j i) = 0) &&
  decide (∀ i, m.flat (fun j => Y j i) = 0) &&
  decide (fee m c.a (shapes c.n) + fee m c.b Y ≠ 0)

lemma not_caught {c : Case} {Y : Ymat} (h : Extension (shapes c.n) c.a c.b Y)
    (hh : spots.any (caught c Y) = true) : False := by
  obtain ⟨m,hm,hx⟩ := List.any_eq_true.mp hh
  simp only [caught,Bool.and_eq_true,decide_eq_true_eq] at hx
  exact hx.2 (h.line m (sound_spots m hm) hx.1.1 hx.1.2)

def finish (c : Case) (v w : D3) : Bool :=
  let t := gram c v w
  each (start c t 3 v w) fun a =>
  each (start c t 4 v w &&& step c t 4 3 a) fun b =>
  each (start c t 5 v w &&& step c t 5 3 a &&& step c t 5 4 b) fun d =>
  each (start c t 6 v w &&& step c t 6 3 a &&& step c t 6 4 b &&& step c t 6 5 d) fun f =>
  spots.any (caught c ![0,v,w,a,b,d,f])

lemma finish_sound {c : Case} {Y : Ymat} (h : Extension (shapes c.n) c.a c.b Y)
    (he : finish c (Y 1) (Y 2) = true) : False := by
  unfold finish at he
  dsimp only at he
  have h₃ := each_ok he (start_hit (c := c) h (i := 3) (by decide))
  have h₄ := each_ok h₃ (v := Y 4) (by
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨start_hit (c := c) h (by decide),step_hit (c := c) h (by decide) (by decide)⟩)
  have h₅ := each_ok h₄ (v := Y 5) (by
    simp only [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨start_hit (c := c) h (by decide),step_hit (c := c) h (by decide) (by decide)⟩,
      step_hit (c := c) h (by decide) (by decide)⟩)
  have h₆ := each_ok h₅ (v := Y 6) (by
    simp only [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨⟨⟨start_hit (c := c) h (by decide),step_hit (c := c) h (by decide) (by decide)⟩,
      step_hit (c := c) h (by decide) (by decide)⟩,step_hit (c := c) h (by decide) (by decide)⟩)
  have hy : (![0,Y 1,Y 2,Y 3,Y 4,Y 5,Y 6] : Ymat) = Y := by
    funext i
    fin_cases i
    · exact (funext h.initial).symm
    all_goals rfl
  rw [hy] at h₆
  exact not_caught h h₆

def eligible (c : Case) (v w : D3) :=
  decide (∀ j, v j ≠ 2 ∧ (v j = 0 → w j ≠ 2)) &&
  decide (key (c.b 0) (v 0) (w 0) ≤ key (c.b 1) (v 1) (w 1)) &&
  decide (key (c.b 1) (v 1) (w 1) ≤ key (c.b 2) (v 2) (w 2)) &&
  decide (4 ≤ metric c 1 0 + d3 v 0) && decide (4 ≤ metric c 2 0 + d3 w 0) &&
  decide (4 ≤ metric c 2 1 + d3 w v)

def scan (c : Case) :=
  [4,10,12,13].all fun i => (List.range 27).all fun j =>
    !(eligible c (decode i) (decode j)) || finish c (decode i) (decode j)

end Check

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Check

lemma initial_code {c : Case} {Y : Ymat} (h : Extension (shapes c.n) c.a c.b Y)
    (ho : Ordered c.a c.b Y) : encode (Y 1) ∈ [4,10,12,13] := by
  have ht : ∀ i, dist (shapes i 1) (shapes i 0) = 2 := by decide +kernel
  have hg := h.gap 1 0 (by decide)
  rw [ht,show Y 0 = 0 from funext h.initial] at hg
  have hh : ∀ a b d : K, let z : D3 := ![a,b,d]
      (∀ i, z i ≠ 2) → 4 ≤ 2 + dist z 0 → encode z ∈ [4,10,12,13] := by decide +kernel
  specialize hh (Y 1 0) (Y 1 1) (Y 1 2)
  rw [show (![Y 1 0,Y 1 1,Y 1 2] : D3) = Y 1 by funext j; fin_cases j <;> rfl] at hh
  exact hh (fun j => (ho.small j).1) hg

lemma scan_sound {c : Case} {Y : Ymat} (h : Extension (shapes c.n) c.a c.b Y)
    (ho : Ordered c.a c.b Y) (hs : scan c = true) : False := by
  have h₁ := List.all_eq_true.mp hs _ (initial_code (c := c) h ho)
  have h₂ := List.all_eq_true.mp h₁ _ (List.mem_range.mpr (codec (Y 2)).2)
  have he : eligible c (Y 1) (Y 2) = true := by
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq]
    have h0 : Y 0 = 0 := funext h.initial
    have hv (i k : B) (hk : k < i) : 4 ≤ metric c i k + d3 (Y i) (Y k) := by
      have hu : dist (Y i) (Y k) = d3 (Y i) (Y k) := Fin.sum_univ_three _
      rw [← hu]
      exact h.gap i k hk
    refine ⟨⟨⟨⟨⟨ho.small,ho.sorted (show (0:C) ≤ 1 by decide)⟩,ho.sorted
      (show (1:C) ≤ 2 by decide)⟩,?_⟩,?_⟩,hv _ _ (by decide)⟩
    · rw [← h0]; exact hv _ _ (by decide)
    · rw [← h0]; exact hv _ _ (by decide)
  simp only [(codec _).1,he,Bool.not_true,Bool.false_or] at h₂
  exact finish_sound h h₂

end Check

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Check

def signs : List ((A → K) × D3) :=
  [(![1,1,1,1],![2,2,1]),
   (![1,1,1,2],![2,1,1]),
   (![1,1,2,1],![2,1,1]),
   (![1,1,2,2],![1,1,1]),
   (![1,2,1,1],![2,1,1]),
   (![1,2,1,2],![1,1,1]),
   (![1,2,2,1],![1,1,1]),
   (![1,2,2,2],![2,2,1]),
   (![1,2,2,1],![2,2,2]),
   (![1,2,1,2],![2,2,2]),
   (![1,1,2,2],![2,2,2])]

lemma key_le {s u v t w z : K} (h : key s u v ≤ key t w z) : t.val ≤ s.val := by
  have hb (x : K) : x.val < 3 := ZMod.val_lt x
  have := hb s
  have := hb t
  have := hb u
  have := hb v
  have := hb w
  have := hb z
  unfold key at h
  omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
lemma all_signs : ∀ u v w x y z : K,
    let a : A → K := ![1,u,v,w]
    let b : D3 := ![x,y,z]
    (decide (∀ i, a i ≠ 0) && decide (∀ j, b j ≠ 0) &&
     decide (z.val ≤ y.val) && decide (y.val ≤ x.val) &&
     decide ((∑ i, a i) + ∑ j, b j = 0)) = true →
     signs.any (fun s => decide (∀ i, s.1 i = a i) && decide (∀ j, s.2 j = b j)) = true := by
  decide +kernel

lemma signs_mem {n a b Y} (h : Extension (shapes n) a b Y) (ho : Ordered a b Y) :
    (a,b) ∈ signs := by
  have hh := all_signs (a 1) (a 2) (a 3) (b 0) (b 1) (b 2)
  have ha : (![1,a 1,a 2,a 3] : A → K) = a := by
    funext i
    fin_cases i
    · exact ho.first.symm
    all_goals rfl
  have hb : (![b 0,b 1,b 2] : D3) = b := by funext j; fin_cases j <;> rfl
  rw [ha,hb] at hh
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  have hi (i j : C) (hij : i ≤ j) : (b j).val ≤ (b i).val := key_le (ho.sorted hij)
  obtain ⟨⟨s,t⟩,hs,hst⟩ := List.any_eq_true.mp (hh
    ⟨⟨⟨⟨h.zn,h.zm⟩,hi 1 2 (by decide)⟩,hi 0 1 (by decide)⟩,h.balance⟩)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hst
  rwa [funext hst.1,funext hst.2] at hs

def checkAll (n : Fin 3) := signs.all fun s => scan ⟨n,s.1,s.2⟩

end Check

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

namespace Check

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma cert0 : checkAll 0 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma cert1 : checkAll 1 = true := by decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 100000000 in
lemma cert2 : checkAll 2 = true := by decide +kernel

lemma checked (n : Fin 3) : checkAll n = true := by
  fin_cases n
  · exact cert0
  · exact cert1
  · exact cert2

end Check

lemma no_sparse (T : Sparse) : False := by
  obtain ⟨n,a,b,Y,h,ho⟩ := T.complete
  have hs := List.all_eq_true.mp (Check.checked n) (a,b) (Check.signs_mem h ho)
  exact Check.scan_sound (c := ⟨n,a,b⟩) h ho hs

lemma generic_bound {P : Map9} (h : Generic P) : 8 ≤ Tver.countT 3 P := by
  by_contra! ht
  obtain ⟨T⟩ := reduce_sparse h ht
  exact no_sparse T

lemma all_bound (P : Map9) : 8 ≤ Tver.countT 3 P := by
  have hd : Dense {Q | Generic Q} := dense_general (d := 3) (k := 2)
  exact (Tver.closed_count 3 3 8).closure_subset (closure_mono
    (show {Q | Generic Q} ⊆ {Q : Map9 | 8 ≤ Tver.countT 3 Q} from fun _ h =>
      generic_bound h) (hd P))

end Nine
end

open Finset
open scoped Classical
noncomputable section
namespace Nine
open Filter SignedTV

lemma main (P : Fin 9 → Tver.Pt 3) : 8 ≤ Tver.countT 3 P := by
  let e : X ≃ Fin 9 := Fintype.equivOfCardEq (by simp [X,Free,Index])
  have hi := image_injective e.injective
  refine (all_bound (P ∘ e)).trans ?_
  rw [Tver.count_fin,Tver.count_fin]
  refine card_le_card_of_injOn (image (image e)) ?_ (image_injective hi).injOn
  intro F hF
  have h := (mem_filter.mp hF).2
  refine mem_filter.mpr ⟨mem_univ _,?_,?_,?_,?_⟩
  · rw [card_image_of_injective _ hi]; exact h.1
  · intro A hA
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
    exact (h.2.1 B hB).image _
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    obtain ⟨B,⟨hB,hb⟩,hu⟩ := h.2.2.1 i
    refine ⟨B.image e,⟨mem_image_of_mem _ hB,mem_image_of_mem _ hb⟩,?_⟩
    rintro A ⟨hA,ha⟩
    obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
    obtain ⟨k,hk,hki⟩ := mem_image.mp ha
    exact congrArg (image e) (hu C ⟨hC,e.injective hki ▸ hk⟩)
  obtain ⟨y,hy⟩ := h.2.2.2
  refine ⟨y,?_⟩
  intro A hA
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hA
  rw [coe_image,← Set.image_comp]
  exact hy B hB

end Nine
end

theorem Conjectures.SierksmaTverberg.SpatialNineThreeParts : (by
  let TverbergValid :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) →
        Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) → Prop) :=
    fun d r P F =>
      F.card = r ∧ (∀ B ∈ F, B.Nonempty) ∧
      (∀ i : Fin ((r - 1) * (d + 1) + 1), ∃! B, B ∈ F ∧ i ∈ B) ∧
      ∃ y : Fin d → ℝ, ∀ B ∈ F, y ∈ convexHull ℝ (P '' (B : Set (Fin ((r - 1) * (d + 1) + 1))))
  let TverbergCount :
      (∀ (d r : ℕ), (Fin ((r - 1) * (d + 1) + 1) → (Fin d → ℝ)) → ℕ) :=
    fun d r P =>
      Nat.card {F : Finset (Finset (Fin ((r - 1) * (d + 1) + 1))) // TverbergValid d r P F}
  exact
    ∀ P : Fin 9 → (Fin 3 → ℝ), 8 ≤ TverbergCount 3 3 P) := by
  exact Nine.main
