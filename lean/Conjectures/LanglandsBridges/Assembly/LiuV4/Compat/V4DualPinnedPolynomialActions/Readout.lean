-- Adapted from the community proof Conjectures.LanglandsBridges.V4DualPinnedPolynomialActions.Readout in this repository.
-- Source revision 8fa8704ccaa999656a23ab15358d4ac9da0cd956, original Git blob 5e520fe03930407b3919720ee33e194d6b004fbe.
-- Import paths point to the compatible assembly copies. C3 is named PinOnlyC3 to avoid a declaration collision.
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.DualHeight
import Conjectures.LanglandsBridges.Assembly.LiuV4.Compat.V4DualPinnedPolynomialActions.ModelRays

namespace PinPeel
noncomputable section
open Orbit4 PinnedJet PinBundle PinLines PinHeight
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 FL ST

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {a b : Xr r} {T : TorusChart r G} {Y Z : Sq K n}

def labels (w : Fin n → Xr r) : Finset (Xr r) :=
  Finset.univ.image (fun z : Fin n × Fin n => w z.1 - w z.2)

theorem label (w : Fin n → Xr r) (i j : Fin n) : w i - w j ∈ labels w :=
  Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩

def part (w : Fin n → Xr r) (a : Xr r) (Y : Sq K n) : Sq K n :=
  Matrix.of fun i j => if w i - w j = a then Y i j else 0

theorem part_entry (w : Fin n → Xr r) (a : Xr r) (Y : Sq K n) (i j : Fin n) :
    part w a Y i j = if w i - w j = a then Y i j else 0 := rfl

theorem sum_part (w : Fin n → Xr r) (Y : Sq K n) :
    ∑ a ∈ labels w, part w a Y = Y := by
  ext i j
  rw [Matrix.sum_apply, Finset.sum_eq_single_of_mem _ (label w i j)]
  · simp only [part_entry,ite_true]
  intro a _ ha
  simp only [part_entry,ite_eq_right (Ne.symm ha)]

def High (w : Fin n → Xr r) (b : Xr r) (d : ℕ) (Y : Sq K n) : Prop :=
  ∀ i j, Y i j ≠ 0 → (d:ℤ) ≤ pairing (w i-w j) b

def cutBlock (w : Fin n → Xr r) (b : Xr r) (d : ℕ) (Y : Sq K n) : Sq K n :=
  Matrix.of fun i j => if pairing (w i-w j) b = d then Y i j else 0

def upper (b : Xr r) (d : ℕ) : Set (Xr r) := {a | (d:ℤ) ≤ pairing a b}

theorem upper_add (b : Xr r) (d : ℕ) : additive (upper b d) := by
  intro x hx y hy
  change (d:ℤ) ≤ pairing x b at hx
  change (d:ℤ) ≤ pairing y b at hy
  change (d:ℤ) ≤ pairing (x+y) b
  rw [pair_add]
  omega

theorem cross_zero {d : ℕ} (hd : 0 < d) (hY : High w b d Y) (hZ : High w b d Z)
    {i j : Fin n} (hij : pairing (w i-w j) b ≤ d) : (Y*Z) i j = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero (fun l _ => ?_)
  by_cases h : Y i l = 0
  · rw [h,zero_mul]
  by_cases h' : Z l j = 0
  · rw [h',mul_zero]
  have hh := hY i l h
  have he := hZ l j h'
  rw [← sub_add_sub_cancel (w i) (w l) (w j),pair_add] at hij
  omega

variable [IsAlgClosed K] {d : ℕ}

theorem part_weight (ht : ∀ t, (T.t t).val = tor w t) (a : Xr r) (Y : Sq K n) :
    weight T a (part w a Y) := by
  apply (PinMatrix.weight_iff T.t ht a _).mp
  intro i j hij
  by_contra hn
  exact hij (by simp only [part_entry,ite_eq_right hn])

theorem high_support (ht : ∀ t, (T.t t).val = tor w t) (hy : High w b d Y) :
    Y ∈ supported T (upper b d) := by
  rw [← sum_part w Y]
  refine Submodule.sum_mem _ (fun a _ => ?_)
  by_cases ha : a ∈ upper b d
  · exact (part_weight ht a Y).supported ha
  have he : part w a Y = 0 := by
    ext i j
    rw [part_entry]
    split
    · rename_i h
      by_contra hn
      have he := hy i j hn
      rw [h] at he
      exact ha he
    rfl
  rw [he]
  exact Submodule.zero_mem _

theorem part_tangent (ht : ∀ t, (T.t t).val = tor w t) (hy : Y ∈ FL.tangent G) (a : Xr r) :
    part w a Y ∈ FL.tangent G := by
  by_cases ha : a ∈ labels w
  · refine FL.extract (FL.tangent G) (labels w) (fun c => part w c Y) ?_ _ ha
    intro t
    have hc := tangent_conj (T.t t) (stable_of_le T.inside t) hy
    rw [← sum_part w Y,Matrix.mul_sum,Matrix.sum_mul] at hc
    have he := Finset.sum_congr (show labels w = labels w from rfl) (fun c _ => part_weight ht c Y t)
    rw [he] at hc
    exact hc
  have hz : part w a Y = 0 := by
    ext i j
    simp only [part_entry,ite_eq_right (show w i-w j ≠ a from fun he => ha (he ▸ label w i j))]
    rfl
  rw [hz]
  exact Submodule.zero_mem _

theorem towards_entry (ht : ∀ t, (T.t t).val = tor w t) (hd : 0 < d)
    (hy : High w b d Y) (z : K) (i j : Fin n) :
    towards T b Y z i j = z^(pairing (w i-w j) b).toNat * Y i j := by
  have he (a : Xr r) : towards T b (part w a Y) z =
      z^(pairing a b).toNat • part w a Y := by
    by_cases ha : 0 < pairing a b
    · exact towards_weight (part_weight ht _ _) ha z
    have hz : part w a Y = 0 := by
      ext u v
      rw [part_entry]
      split
      · rename_i h
        by_contra hn
        have hw := hy u v hn
        rw [h] at hw
        omega
      rfl
    rw [hz,smul_zero]
    unfold towards
    split <;> simp
  have hh : towards T b Y z = ∑ a ∈ labels w, towards T b (part w a Y) z := by
    by_cases hz : z = 0
    · simp [hz,towards_zero]
    simp only [towards,dite_eq_right hz,← Matrix.sum_mul,← Matrix.mul_sum,sum_part]
  rw [hh, Matrix.sum_apply, Finset.sum_eq_single_of_mem _ (label w i j)]
  · rw [he,Matrix.smul_apply,part_entry,ite_eq_left rfl,smul_eq_mul]
  intro a _ ha
  rw [he,Matrix.smul_apply,part_entry,ite_eq_right (Ne.symm ha),smul_zero]

theorem lowest_tangent (ht : ∀ t, (T.t t).val = tor w t) (e : ℕ) (y : G)
    (hy : High w b (e+1) (y.val.val-1)) :
    cutBlock w b (e+1) (y.val.val-1) ∈ FL.tangent G := by
  have hpos : ∀ a ∈ upper b (e+1), 0 < pairing a b := by
    intro a ha
    change (((e+1:ℕ):ℤ)) ≤ pairing a b at ha
    omega
  have hz : (0 : Xr r) ∉ upper b (e+1) := by
    intro h
    have he := hpos 0 h
    simp [pairing] at he
  have hm : y.val ∈ flow T G _ (upper_add b (e+1)) :=
    (mem_flow_iff _ hz _).mpr ⟨y.property,high_support ht hy⟩
  obtain ⟨g,hg⟩ := path_poly hpos hm
  have hgG : Point G g := by
    apply poly_point
    intro z
    rw [hg]
    exact flow_le _ _ _ _ (path_mem (stable_of_le T.inside) b hm z)
  refine tangent_of_top (i := e) (plug (tau K (e+2)) g)
    (hgG.map (Polynomial.aeval (tau K (e+2)))) ?_
  rw [plug_val,← map_one (polyVal (K := K) (n := n) (tau K (e+2))),← sub_eq_iff_eq_add',
    ← map_sub]
  apply Matrix.ext
  intro i j
  let m := pairing (w i-w j) b
  let u := (y.val.val-1) i j
  have he : (g.val-1) i j = Polynomial.X ^ m.toNat * Polynomial.C u := by
    apply polynomial_ext
    intro x
    rw [← polyVal_apply,map_sub,map_one,← plug_val,hg,path_val,add_sub_cancel_left,
      towards_entry ht (by omega) hy,map_mul,Polynomial.aeval_C,Polynomial.aeval_X_pow]
    rfl
  rw [polyVal_apply,he,map_mul,Polynomial.aeval_X_pow,Polynomial.aeval_C]
  change tau K (e+2) ^ m.toNat * algebraMap K _ u =
    topCoeff K e * algebraMap K _ (if m = ((e+1 : ℕ):ℤ) then u else 0)
  by_cases hu : u = 0
  · simp [hu]
  have hw : ((e+1:ℕ):ℤ) ≤ m := hy i j hu
  split
  · rename_i hi
    rw [show m.toNat = e+1 by omega]
    rfl
  · rename_i hi
    rw [pow_eq_zero_of_le (show e+2 ≤ m.toNat by omega) (tau_pow K (e+2)),
      zero_mul,map_zero,mul_zero]

theorem first_mat {U : K → G} {g : GroupMatrices n (Polynomial K)}
    (hU : ∀ s, (U s).val = plug s g) (hc : Curve T G a Y g) :
    cmat g.val 1 = Y := by
  obtain ⟨P,hP,hj⟩ := PinLines.initial hU hc
  apply Matrix.ext
  intro i j
  have he : P (true,i,j) = PinLines.curveCoords g (true,i,j) := by
    apply MvPolynomial.funext
    intro s
    exact (hP s _).trans (PinLines.along_plug hU s _).symm
  have hh := hj (true,i,j)
  rw [he,PinLines.onevar_jet,PinLines.curveCoords,AlgEquiv.apply_symm_apply] at hh
  exact hh

theorem leading {U : K → G} (ht : ∀ t, (T.t t).val = tor w t)
    (hu : RootMap T G a (fun s => (U s).val))
    (hd : 0 < d) (ha : pairing a b = d) :
    ∃ A : Sq K n, pinning G w a A ∧
      ∀ (z : K) (i j : Fin n), pairing (w i-w j) b ≤ d →
        ((U z).val.val-1) i j = z * A i j := by
  obtain ⟨A,g,hA,hn,hw,hc,hg⟩ := from_rootMap hu
  refine ⟨A,(pin_iff ht).mpr ⟨hn,hA,hw⟩,?_⟩
  have h1 : cmat g.val 1 = A := first_mat (U := U) (fun s => (hg s).symm) hc
  intro z i j hij
  have hzero (m : ℕ) (hm : 2 ≤ m) : cmat g.val m i j = 0 := by
    by_contra hh
    have he := (PinMatrix.weight_iff T.t ht (m • a) _).mpr (cmat_weight hc.eqv m) i j hh
    rw [he,pairing_natural,ha] at hij
    have hh' : (2:ℤ) ≤ m := by omega
    nlinarith
  let N := (g.val i j).natDegree + 2
  have hp : g.val i j = ∑ k ∈ Finset.range N,
      Polynomial.C ((g.val i j).coeff k) * Polynomial.X^k :=
    Polynomial.as_sum_range_C_mul_X_pow' _ (show (g.val i j).natDegree < N by unfold N; omega)
  unfold N at hp
  have ehg : plug z g = (U z).val := hg z
  rw [← ehg,plug_val,Matrix.sub_apply,polyVal_apply,hp,map_sum,Finset.sum_range_succ',
    Finset.sum_range_succ']
  have he (m : ℕ) : (g.val i j).coeff (m+1+1) = 0 := hzero _ (by omega)
  simp only [he,map_zero,zero_mul,Finset.sum_const_zero,
    zero_add,map_mul,Polynomial.aeval_C,Polynomial.aeval_X,pow_zero,pow_one,mul_one]
  have h0 : (g.val i j).coeff 0 = (1 : Sq K n) i j :=
    congrArg (fun M => M i j) ((cmat_zero g.val).trans hc.zero)
  have hh : (g.val i j).coeff 1 = A i j := congrArg (fun M => M i j) h1
  simp [h0,hh,mul_comm]

end
end PinPeel





namespace PinPeel
noncomputable section
open Orbit4 PinnedJet PinBundle PinLines PinHeight
open ResearchSupport.Defs.Ramanujan.PinOnlyC3 FL ST MvPolynomial

variable {K : Type} [Field K] {n r : ℕ} {G : Subgroup (Sq K n)ˣ}
    {w : Fin n → Xr r} {R : Finset (Xr r × Xr r)}
    {a b : Xr r} {T : TorusChart r G} {Y Z : Sq K n}

abbrev Input (K : Type) [Field K] (n : ℕ) := MvPolynomial (Fin n × Fin n) K
abbrev Word (K : Type) [Field K] (n r : ℕ) := List (Xr r × Input K n)
def coords (y : G) (i : Fin n × Fin n) : K := y.val.val i.1 i.2
def evalWord (U : Xr r → K → G) (l : Word K n r) (y : G) :=
  (l.map fun z => U z.1 (eval (coords y) z.2)).prod

def polynomial (F : G → G) : Prop :=
  ∀ i j, ∃ p : Input K n, ∀ y, eval (coords y) p = (F y).val.val i j

def Piece (T : TorusChart r G) (b : Xr r) (U : Xr r → K → G) (F : G → G) :=
  polynomial F ∧ ∃ l : Word K n r,
    (∀ z ∈ l, Positive T G z.1 ∧ 0 < pairing z.1 b) ∧ ∀ y, y = evalWord U l y * F y

variable {F : G → G} {U : Xr r → K → G}

theorem mul_poly {H : G → G} (hf : polynomial F) (hh : polynomial H) :
    polynomial (fun y => F y * H y) := by
  choose f hF using hf
  choose g hH using hh
  intro i j
  refine ⟨∑ u, f i u * g u j,?_⟩
  intro y
  change _ = ((F y).val.val * (H y).val.val) i j
  simp only [map_sum,map_mul,hF,hH,Matrix.mul_apply]

theorem root_poly (hu : RootMap T G a (fun t => (U a t).val)) (p : Input K n) :
    polynomial (fun y => U a (eval (coords y) p)) := by
  intro i j
  obtain ⟨q,hq⟩ := hu.2.2.2.2.1 i j
  refine ⟨Polynomial.eval₂ C p q,?_⟩
  intro y
  have h : (eval (coords y)).comp (Polynomial.eval₂RingHom C p) =
      Polynomial.evalRingHom (eval (coords y) p) := by
    apply Polynomial.ringHom_ext
    · intro c
      simp
    · simp
  exact (DFunLike.congr_fun h q).trans (hq _).symm

theorem grow (hf : Piece T b U F)
    (hu : RootMap T G a (fun t => (U a t).val)) (ha : 0 < pairing a b) (p : Input K n) :
    Piece T b U (fun y => U a (-(eval (coords y) p)) * F y) := by
  obtain ⟨hP,l,hl,he⟩ := hf
  refine ⟨?_,l ++ [(a,p)],?_,?_⟩
  · simpa only [map_neg] using mul_poly (root_poly (U := U) hu (-p)) hP
  · intro z hz
    rcases List.mem_append.mp hz with hm|hm
    · exact hl _ hm
    · obtain rfl := List.mem_singleton.mp hm
      exact ⟨⟨_,hu⟩,ha⟩
  · intro y
    have hui (t : K) : U a t * U a (-t) = 1 := by
      apply Subtype.ext
      exact (hu.2.2.1 t (-t)).symm.trans (by rw [add_neg_cancel];exact hu.2.1)
    have hp : evalWord U (l ++ [(a,p)]) y = evalWord U l y * U a (eval (coords y) p) := by
      simp [evalWord]
    rw [hp,mul_assoc,← mul_assoc (U a _),hui,one_mul]
    exact he y

variable [IsAlgClosed K] {d : ℕ}

theorem projection (ht : ∀ t, (T.t t).val = tor w t) (hd : 0 < d)
    (ha : pairing a b = d) (y : G) (hy : High w b d (y.val.val-1)) :
    part w a (y.val.val-1) ∈ FL.tangent G := by
  cases d with
  | zero => omega
  | succ e =>
    have h := part_tangent ht (lowest_tangent ht e y hy) a
    have eq : part w a (cutBlock w b (e+1) (y.val.val-1)) = part w a (y.val.val-1) := by
      ext i j
      simp only [part_entry,cutBlock,Matrix.of_apply]
      split
      · rename_i he
        rw [he,ite_eq_left ha]
      rfl
    rwa [eq] at h

omit [IsAlgClosed K] in
theorem root_high {Z : Sq K n}
    (hZ : pinning G w a Z) (ha : pairing a b = d) {z : K} {u : G}
    (hu : ∀ i j, pairing (w i-w j) b ≤ d → (u.val.val-1) i j = z * Z i j) :
    High w b d (u.val.val-1) := by
  intro i j h
  by_contra hn
  have e := hu i j (le_of_not_ge hn)
  have hne : Z i j ≠ 0 := fun hz => h (by rw [e,hz,mul_zero])
  exact hn (by rw [hZ.2.1 i j hne,ha])

omit [IsAlgClosed K] in
theorem low_mul (hd : 0 < d) {u z : G}
    (hu : High w b d (u.val.val-1)) (hz : High w b d (z.val.val-1))
    {i j : Fin n} (hij : pairing (w i-w j) b ≤ d) :
    ((u*z).val.val-1) i j = (u.val.val-1) i j + (z.val.val-1) i j := by
  have h : (u*z).val.val-1 = (u.val.val-1)*(z.val.val-1) +
      ((u.val.val-1)+(z.val.val-1)) := by
    change u.val.val * z.val.val - 1 = _
    rw [sub_mul,mul_sub,mul_one,one_mul]
    abel
  rw [h,Matrix.add_apply,cross_zero hd hu hz hij,zero_add,Matrix.add_apply]

theorem scalar_readout (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hd : 0 < d) (ha : pairing a b = d) (hf : polynomial F) (hZ : pinning G w a Z) :
    ∃ p : Input K n, ∀ y, High w b d ((F y).val.val-1) →
      part w a ((F y).val.val-1) = eval (coords y) p • Z := by
  obtain ⟨i,j,hij⟩ : ∃ i j, Z i j ≠ 0 := by
    by_contra! hn
    exact hZ.1 (Matrix.ext hn)
  have e := hZ.2.1 i j hij
  obtain ⟨P,hP⟩ := hf i j
  refine ⟨(P - C ((1 : Sq K n) i j))*C (Z i j)⁻¹,?_⟩
  intro y hy
  have hpart : ∃ c : K, part w a ((F y).val.val-1) = c • Z := by
    obtain ⟨hn,hz,hw⟩ := (pin_iff ht).mp hZ
    have hne : a ≠ 0 := by
      intro he
      rw [he,show pairing (0:Xr r) b = 0 by simp [pairing]] at ha
      omega
    exact same_root (geom h) hne hn hz hw (projection ht hd ha (F y) hy) (part_weight ht _ _)
  obtain ⟨c,hc⟩ := hpart
  have hj := congrArg (fun M => M i j) hc
  change part w a _ i j = (c • Z) i j at hj
  rw [part_entry,ite_eq_left e,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul] at hj
  rw [hc,map_mul,map_sub,eval_C,eval_C,hP,hj,mul_inv_cancel_right₀ hij]

def supplied (T : TorusChart r G) (b : Xr r) (U : Xr r → K → G) :=
  ∀ a, Positive T G a → 0 < pairing a b → RootMap T G a (fun t => (U a t).val)

def raises (w : Fin n → Xr r) (b : Xr r) (y : G) := High w b 1 (y.val.val-1)

/-- One fixed weight is eliminated for an entire family. -/
theorem eliminate (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hu : supplied T b U) (hd : 0 < d) (ha : pairing a b = d)
    (hf : Piece T b U F) :
    ∃ F' : G → G, Piece T b U F' ∧ ∀ y : G, High w b d ((F y).val.val-1) →
      ∀ i j, pairing (w i-w j) b ≤ d →
        ((F' y).val.val-1) i j = if w i-w j = a then 0 else ((F y).val.val-1) i j := by
  have hp : 0 < pairing a b := by omega
  by_cases hr : Positive T G a
  · have hv := hu a hr hp
    obtain ⟨Z,hZ,hv'⟩ := leading ht (U := U a) hv hd ha
    obtain ⟨p,hp'⟩ := scalar_readout h ht hd ha hf.1 hZ
    refine ⟨_,grow hf hv hp p,?_⟩
    intro y hy i j hij
    let t := eval (coords y) p
    have hhigh := root_high (u := U a (-t)) hZ ha (hv' (-t))
    change ((U a (-t) * F y).val.val-1) i j = _
    rw [low_mul hd hhigh hy hij,hv' _ _ _ hij,neg_mul]
    have he := congrArg (fun M => M i j) (hp' y hy)
    change part w a _ i j = (t • Z) i j at he
    rw [part_entry,Matrix.smul_apply,smul_eq_mul] at he
    change -(t * Z i j) + _ = _
    rw [← he]
    split <;> simp
  · refine ⟨F,hf,?_⟩
    intro y hy i j hij
    split
    · rename_i e
      have hne : a ≠ 0 := by
        intro he
        rw [he,show pairing (0:Xr r) b = 0 by simp [pairing]] at ha
        omega
      by_contra hn
      apply hr
      refine positive (geom h) hne ⟨_,projection ht hd ha (F y) hy,?_,part_weight ht _ _⟩
      intro heq
      have q := congrArg (fun M => M i j) heq
      exact hn (by simpa only [part_entry,ite_eq_left e,Matrix.zero_apply] using q)
    rfl

theorem level (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hu : supplied T b U) (hd : 0 < d) (hf : Piece T b U F)
    (s : Finset (Xr r)) (hs : ∀ x ∈ s, pairing x b = d) :
    ∃ F' : G → G, Piece T b U F' ∧ ∀ y : G, High w b d ((F y).val.val-1) →
      High w b d ((F' y).val.val-1) ∧
      ∀ i j, w i-w j ∈ s → ((F' y).val.val-1) i j = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨F,hf,fun y hy => ⟨hy,fun _ _ hm => False.elim (Finset.notMem_empty _ hm)⟩⟩
  | @insert a s _ ih =>
    obtain ⟨f,hf',he⟩ := ih (fun z h => hs z (Finset.mem_insert_of_mem h))
    have ha := hs a (Finset.mem_insert_self _ _)
    obtain ⟨g,hg,hg'⟩ := eliminate h ht hu hd ha hf'
    refine ⟨g,hg,?_⟩
    intro y hy
    obtain ⟨hl,hz⟩ := he y hy
    constructor
    · intro i j hn
      by_contra lt
      rw [hg' y hl i j (le_of_not_ge lt)] at hn
      split at hn
      · exact hn rfl
      exact lt (hl i j hn)
    · intro i j hij
      rw [hg' y hl i j (hs _ hij).le]
      split
      · rfl
      · rename_i hne
        exact hz i j ((Finset.mem_insert.mp hij).resolve_left hne)

theorem steps (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hu : supplied T b U) (m : ℕ) :
    ∃ F : G → G, Piece T b U F ∧
      ∀ y, raises w b y → High w b (m+1) ((F y).val.val-1) := by
  induction m with
  | zero =>
    refine ⟨id,⟨?_,[],by simp,?_⟩,fun y hy => hy⟩
    · exact fun i j => ⟨MvPolynomial.X (i,j),fun y => eval_X _⟩
    · intro y
      simp [evalWord]
  | succ m ih =>
    obtain ⟨F,hf,he⟩ := ih
    let s := (labels w).filter (fun a => pairing a b = (↑(m+1:ℕ):ℤ))
    have hs : ∀ a ∈ s, pairing a b = ((m+1:ℕ):ℤ) := fun _ ha => (Finset.mem_filter.mp ha).2
    obtain ⟨f,hf',hv⟩ := level h ht hu (Nat.succ_pos m) hf s hs
    refine ⟨f,hf',?_⟩
    intro y hy i j hn
    obtain ⟨hh,hz⟩ := hv y (he y hy)
    have hle := hh i j hn
    have hne : pairing (w i-w j) b ≠ ((m+1:ℕ):ℤ) :=
      fun eq => hn (hz i j (Finset.mem_filter.mpr ⟨label w i j,eq⟩))
    omega

/-- Global polynomial coordinates in the entries of the matrix itself.
The list of roots and all polynomials are chosen before the input y. -/
theorem readout (h : Model G w R) (ht : ∀ t, (T.t t).val = tor w t)
    (hu : supplied T b U) :
    ∃ l : Word K n r, (∀ z ∈ l, Positive T G z.1 ∧ 0 < pairing z.1 b) ∧
      ∀ y : G, raises w b y → y = evalWord U l y := by
  let M := (labels w).sup fun a => (pairing a b).toNat
  obtain ⟨F,⟨_,l,hl,he⟩,hh⟩ := steps h ht hu M
  refine ⟨l,hl,?_⟩
  intro y hy
  have hz : F y = 1 := by
    apply Subtype.ext
    apply Units.ext
    change (F y).val.val = 1
    apply sub_eq_zero.mp
    ext i j
    by_contra hn
    have ha := hh y hy i j hn
    have hm : (pairing (w i-w j) b).toNat ≤ M :=
      Finset.le_sup (f := fun a => (pairing a b).toNat) (label w i j)
    omega
  have h0 := he y
  rwa [hz,mul_one] at h0

end
end PinPeel
