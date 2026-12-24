import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Formulas
import Conjectures.Bsd.ClosureP03TowerExistence.Boundaries
import Conjectures.Bsd.ClosureP03TowerExistence.MatrixBlocks

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/Metric/Extend.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve.Proj

open Function AG

variable {E : Curve}

variable {K : Type} [Field K] (O : ValuationSubring K)

private theorem affine_mem {x y : K} (h : E.On x y) (hx : x ∈ O) :
    ∃ P : E.Proj O, P.map O.subtype = affine x y h := by
  have hy : y ∈ O := by
    have : y ^ 2 ∈ O := h.symm ▸ add_mem
      (add_mem (pow_mem hx _) (mul_mem (intCast_mem O _) hx)) (intCast_mem O _)
    rwa [← O.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le (n := 2) (by decide),
      O.valuation_le_one_iff] at this
  have h' : E.On (⟨x,hx⟩ : O) ⟨y,hy⟩ := by
    unfold On
    apply O.subtype_injective
    rw [map_pow, root_map_add, root_map_add, map_pow, root_map_mul, map_intCast, map_intCast]
    exact h
  exact ⟨_, map_affine _ _ _ h'⟩

private theorem valuation_eq {x y : K} (h : E.On x y) (hx : 1 < O.valuation x) :
    O.valuation y ^ 2 = O.valuation x ^ 3 := by
  have hlow : O.valuation (E.a * x + E.b) ≤ O.valuation x := by
    refine (O.valuation.map_add ..).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_of_le_one_left (zero_le_one.trans hx.le)
        ((O.valuation_le_one_iff _).mpr (intCast_mem O _))
    · exact ((O.valuation_le_one_iff _).mpr (intCast_mem O _)).trans hx.le
  rw [← map_pow, h, add_assoc, ← map_pow]
  apply O.valuation.map_add_eq_of_lt_left
  refine hlow.trans_lt ?_
  rw [map_pow]
  simpa using pow_lt_pow_right₀ hx (show 1 < 3 by decide)

private theorem lift_scale (Q : E.Proj K) (u : K) (hne : u ≠ 0)
    (hx : O.valuation (Q.scale u).x = 1)
    (hy : (Q.scale u).y = (Q.scale u).x)
    (hz : O.valuation (Q.scale u).z < 1) :
    ∃ P : E.Proj O, P.map O.subtype = Q := by
  let X : O := ⟨_, (O.valuation_le_one_iff _).mp hx.le⟩
  let Z : O := ⟨_, (O.valuation_le_one_iff _).mp hz.le⟩
  have hX : IsUnit X := (O.valuation_eq_one_iff _).mpr hx
  have hZ : ¬ IsUnit Z := (O.valuation_eq_one_iff _).not.mpr hz.ne
  have he : X^2 = X^3 + E.a * X * Z^4 + E.b * Z^6 := by
    apply O.subtype_injective
    simp only [map_add, map_mul, map_pow, map_intCast]
    exact (congrArg (· ^ 2) hy.symm).trans (Q.good.eqn_scale u)
  let P : E.Proj O := ⟨⟨X,X,Z⟩, he, .inr ⟨hZ, hX, rfl⟩⟩
  exact ⟨P, (P.map_eq O.subtype (Q := Q) (isUnit_iff_ne_zero.mpr hne) (Raw.ext rfl hy.symm rfl)).1⟩

private theorem affine_notMem {x y : K} (h : E.On x y) (hx : x ∉ O) :
    ∃ P : E.Proj O, P.map O.subtype = affine x y h := by
  rw [← O.valuation_le_one_iff, not_le] at hx
  have he := valuation_eq O h hx
  have hxy : O.valuation x < O.valuation y := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (n := 2) (by decide)).mp
    rw [he]
    exact pow_lt_pow_right₀ hx (by decide)
  have hxpos := zero_lt_one.trans hx
  have hypos := hxpos.trans hxy
  have hxne := O.valuation.zero_iff.not.mp hxpos.ne'
  have hyne := O.valuation.zero_iff.not.mp hypos.ne'
  apply lift_scale O _ (x/y) (div_ne_zero hxne hyne)
  · rw [Raw.scale_x, x_affine, map_mul, map_pow, map_div₀, div_pow, ← mul_div_assoc,
      ← pow_succ', he, div_self (pow_pos hxpos _).ne']
  · rw [Raw.scale_y, Raw.scale_x, y_affine, x_affine, pow_succ' _ 2, ← mul_assoc,
      mul_div_cancel₀ _ hyne]
  · rw [Raw.scale_z, z_affine, one_mul, map_div₀]
    exact (div_lt_one₀ hypos).mpr hxy

theorem map_val_bijective : Bijective (map (E := E) O.subtype) := by
  refine ⟨map_injective O.subtype_injective, ?_⟩
  intro P
  induction P using Proj.cases with
  | zero => exact ⟨0, map_zero _⟩
  | affine x y h =>
    by_cases hx : x ∈ O
    · exact affine_mem O h hx
    · exact affine_notMem O h hx

instance {A : Type} [CommRing A] : (E.X A).ValProper where
  bijective V _ _ f hf := by
    change Bijective (map (E := E) f.toRingHom)
    rw [show f.toRingHom = V.subtype from RingHom.ext hf]
    exact map_val_bijective V

end Conjectures.Bsd.SeedEcTower.Curve.Proj

end

end

end


/- Adapted from EC/RR/Coh.lean -/

section

namespace Conjectures.Bsd.SeedEcTower

open CategoryTheory AG AG.Space

noncomputable def AG.Line.euler
    {F : Type} [Field F] {X : Space F} (L : Line X) : ℝ :=
  RRAux.euler F L.H

namespace RRAux

class Coh : Prop where
  euler_pt {F : Type} [Field F] (L : Line (pt F)) :
    L.euler = 1

  euler_iso {F : Type} [Field F] {X Y : Space F}
    [X.Admissible] [Y.Admissible] (L : Line X) (e : Y ≅ X) :
    L.euler = (L.pull e.hom).euler

  euler_divisor {F : Type} [Field F] {X Y : Space F}
    [X.Projective] [Y.Projective] (L T : Line X) {s : X.Fn}
    (hs : s ∈ T.sects) (hc : X.Cartier s) (f : Y ⟶ X)
    (hi : ∀ {R}, Function.Injective (fun y : Y R => f y))
    (hz : ∀ {R} (x : X R), s x = 0 ↔ ∃ y, f y = x) :
    L.euler = (L - T).euler + (L.pull f).euler

  of_fibers {A : Type} [CommRing A] {X : Space A} [X.Projective]
    (L : Line X) (q : ℕ)
    (h : ∀ {F : Type} [Field F] [IsAlgClosed F] (φ : A →+* F),
      (L.base φ).Concentrated q) :
    L.Concentrated q ∧ L.GoodBaseChange

  of_pic {F : Type} [Field F] {X : Space F} [X.Admissible]
    {L M : Line X} (h : L.pic = M.pic) {q : ℕ} :
    Subsingleton (M.H q) → Subsingleton (L.H q)

  of_pull {F : Type} [Field F] {X : Space F} [X.Admissible]
    (L : Line X) (f g : X ⟶ X) {q : ℕ}
    (hi : Function.Injective (L.Hpull (g ≫ f) q)) :
    Subsingleton ((L.pull f).H q) → Subsingleton (L.H q)

  outerProduct_concentrated {F : Type} [Field F] {ι : Type} [Fintype ι]
    {X : ι → Space F} [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (q : ι → ℕ)
    (h : ∀ i, (L i).Concentrated (q i)) :
    (∑ i, (L i).pull (proj X i)).Concentrated (∑ i, q i)

  outerProduct_vanishes {F : Type} [Field F] {ι : Type} [Fintype ι]
    {X : ι → Space F} [∀ i, (X i).Projective]
    (L : ∀ i, Line (X i)) (j : ι)
    (h : (L j).Vanishes) :
    (∑ i, (L i).pull (proj X i)).Vanishes

  projective_pi {A : Type} [CommRing A] {ι : Type} [Finite ι]
    (X : ι → Space A) [∀ i, (X i).Projective] :
    (Space.pi X).Projective

  finrank_sects {F : Type} [Field F] {X : Space F} [X.Admissible] (L : Line X) :
    Module.finrank F L.sects = Module.finrank F (L.H 0)

end RRAux

end Conjectures.Bsd.SeedEcTower

end


/- Adapted from EC/Tower/Build/Through.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower.Construction

open CategoryTheory AG AG.Space Filter

variable {G : Type*} [AddCommGroup G] {D n : ℕ}

private lemma baer (h : ∀ n : ℕ, 0 < n → Function.Surjective ((n • ·) : G → G)) :
    Module.Baer ℤ G := by
  let := divisibleByOfSMulRightSurj G ℕ (fun hn => h _ (Nat.pos_of_ne_zero hn))
  let := AddGroup.divisibleByIntOfDivisibleByNat G
  exact Module.Baer.of_divisible G

private lemma through (h : Module.Baer ℤ G) (hD : 0 < D) (x : G) :
    ∃ q : ℕ → G, q D = x ∧ ∀ d n : ℕ, 0 < d → 0 < n → n • q (d*n) = q d := by
  let f : ℤ →+ G := .mk' (· • x) (fun _ _ => add_smul _ _ _)
  obtain ⟨g,hg⟩ := h.extension_property_addMonoidHom (Int.castAddHom ℚ)
    Int.cast_injective f
  refine ⟨fun d => g ((D:ℚ) / d), ?_, ?_⟩
  · have : g (↑(1:ℤ)) = (1:ℤ) • x := DFunLike.congr_fun hg 1
    rwa [Int.cast_one, one_smul, ← div_self (Nat.cast_ne_zero.mpr hD.ne' : (D:ℚ) ≠ 0)] at this
  · intro d n _ hn
    rw [← map_nsmul, Nat.cast_mul, nsmul_eq_mul, ← div_div]
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]

private lemma extend {H : Type*} [AddCommGroup H] (h : Module.Baer ℤ G)
    (R : H → G → Prop) (zero : R 0 0)
    (add : ∀ a b x y, R a x → R b y → R (a+b) (x+y))
    (neg : ∀ a x, R a x → R (-a) (-x))
    (uniq : ∀ a x y, R a x → R a y → x = y) :
    ∃ f : H →+ G, ∀ a x, R a x → f a = x := by
  let S : AddSubgroup (H × G) :=
    { carrier := {p | R p.1 p.2}
      zero_mem' := zero, add_mem' := add _ _ _ _
      neg_mem' := neg _ _ }
  let i : S →+ H := (AddMonoidHom.fst _ _).comp S.subtype
  have hi : Function.Injective i := by
    rintro ⟨⟨a,x⟩,ha⟩ ⟨⟨b,y⟩,hb⟩ (rfl : a = b)
    cases uniq a x y ha hb
    rfl
  obtain ⟨f,hf⟩ := h.extension_property_addMonoidHom i hi
    ((AddMonoidHom.snd _ _).comp S.subtype)
  exact ⟨f,fun a x hax => DFunLike.congr_fun hf ⟨(a,x),hax⟩⟩

variable {K : Type} [Field K] {X : Space K} [X.Group]

private lemma units_baer (K : Type) [Field K] [IsAlgClosed K] :
    Module.Baer ℤ (Additive Kˣ) := by
  apply baer
  intro n hn u
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (u.toMul : K) hn
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact u.toMul.ne_zero (hx.symm.trans (zero_pow hn.ne'))
  refine ⟨Additive.ofMul (Units.mk0 x hx0), Additive.toMul.injective (Units.ext ?_)⟩
  change (↑((Units.mk0 x hx0) ^ n) : K) = _
  rw [Units.val_pow_eq_pow_val]
  exact hx

private def Test (q : ℕ → X (.self K)) (L : ℕ → Line X) (x : K) : Prop :=
  ∀ᶠ d in divFilter, ∃ s, (L d).Rigid 0 s ∧ s (q d) = x

private lemma exists_character [X.ProperConnected] [IsAlgClosed K] (q : ℕ → X (.self K)) :
    ∃ f : (ℕ → Line X) →+ Additive Kˣ,
      ∀ L x, Test q L x → ((f L).toMul : K) = x := by
  suffices ∃ f : (ℕ → Line X) →+ Additive Kˣ, ∀ L (u : Additive Kˣ), Test q L (u.toMul : K) → f L = u by
    obtain ⟨f,hf⟩ := this
    refine ⟨f, fun L x hx => ?_⟩
    obtain ⟨d,s,hs,e⟩ := Eventually.exists hx
    have hu : IsUnit x := e ▸ hs.isUnit.map (Fn.eval (q d))
    rw [hf L (Additive.ofMul hu.unit) hx]
    rfl
  refine extend (units_baer K) (fun L u => Test q L (u.toMul : K)) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun _ => ⟨1,.one,rfl⟩
  · intro L M u v hx hy
    refine (Eventually.and hx hy).mono ?_
    rintro d ⟨⟨s,hs,e⟩,⟨t,ht,e'⟩⟩
    refine ⟨_,hs.mul ht, ?_⟩
    change s (q d) * t (q d) = _
    rw [e,e']
    rfl
  · intro L u hx
    refine Eventually.mono hx ?_
    rintro d ⟨s,hs,e⟩
    let v := hs.isUnit.unit
    refine ⟨_, Line.Rigid.inv (u := v) hs, ?_⟩
    apply u.toMul.isUnit.mul_left_cancel
    rw [show (-u).toMul = u.toMul⁻¹ from rfl, Units.mul_inv, ← e]
    exact congrArg (Fn.eval (q d)) (Units.mul_inv v)
  · intro L u v hx hy
    obtain ⟨d,⟨s,hs,e⟩,t,ht,e'⟩ := (Eventually.and hx hy).exists
    cases hs.unique ht
    exact Additive.toMul.injective (Units.ext (e.symm.trans e'))

private lemma character_congr {q : ℕ → X (.self K)}
    {f : (ℕ → Line X) →+ Additive Kˣ}
    (hf : ∀ L x, Test q L x → ((f L).toMul : K) = x)
    {L M} (e : L =ᶠ[divFilter] M) : f L = f M := by
  rw [← sub_eq_zero, ← map_sub]
  apply Additive.toMul.injective
  apply Units.ext
  change _ = 1
  apply hf
  refine e.mono fun d hd => ?_
  rw [Pi.sub_apply, hd, sub_self]
  exact ⟨1,.one,rfl⟩

lemma compatible_through [X.ProperConnected] [IsAlgClosed K]
    (h : ∀ n : ℕ, 0 < n → Function.Surjective ((n • ·) : X (.self K) → X (.self K)))
    (hD : 0 < D) (x : X (.self K)) :
    ∃ p : Compatible X, (p.get D hD).val = x := by
  obtain ⟨q,hq,hcompat⟩ := through (baer h) hD x
  obtain ⟨f,hf⟩ := exists_character q
  let trans (d : ℕ) (L : Line X) (m : ℕ) := L.pull ((m / d) • 𝟙 X)
  let get (d : ℕ) (hd : 0 < d) : Framed X :=
    { val := q d
      basis L := (f (trans d L)).toMul
      basis_add := by
        intro L M
        have e : trans d (L + M) = trans d L + trans d M := funext fun _ => Line.pull_add ..
        rw [e, map_add]
        rfl
      basis_rigid := by
        intro L s hs
        apply hf
        refine ((divFilter.eventually_dvd hd).and divFilter.eventually_pos).mono ?_
        rintro _ ⟨⟨n,rfl⟩,hpos⟩
        unfold trans
        rw [Nat.mul_div_cancel_left _ hd]
        refine ⟨_, hs.comap _ ((Hom.Additive.id.nsmul n).zero_comp), ?_⟩
        exact congrArg (fun z => s z) (hcompat d n hd (Nat.pos_of_mul_pos_left hpos)) }
  refine ⟨⟨get, ?_⟩,hq⟩

  intro d n hd hn
  refine Framed.ext (hcompat d n hd hn).symm ?_
  intro L
  suffices f (trans d L) = f (trans (d*n) (L.pull (n • 𝟙 X))) from
    congrArg (fun v : Additive Kˣ => (v.toMul : K)) this
  apply character_congr hf
  refine (divFilter.eventually_dvd (Nat.mul_pos hd hn)).mono ?_
  rintro _ ⟨m,rfl⟩
  change L.pull _ = L.pull ((((d*n*m)/(d*n)) • 𝟙 X) ≫ (n • 𝟙 X))
  rw [Nat.mul_div_cancel_left _ (Nat.mul_pos hd hn), mul_assoc, Nat.mul_div_cancel_left _ hd,
    Hom.comp_nsmul, Category.comp_id, mul_smul]

end Conjectures.Bsd.SeedEcTower.Tower.Construction

end


/- Adapted from EC/Tower/Color.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

namespace QSubring

end QSubring

namespace Color

open scoped Classical
variable {g : Prop}

end Color

namespace QMat

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

namespace Graded

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : QMat ι κ}

variable [SubringClass S ℍ]

end Graded

end QMat

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/ColorCurve.lean -/

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/Width.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

variable {ι κ : Type} {S : Type} [SetLike S ℍ] {C : Type}

namespace HMat

end HMat

variable {K : C → S} {c : ι → C} {d : κ → C} {A B : HMat ι}

namespace HMat.Graded

variable [SubringClass S ℍ]

variable [StarMemClass S ℍ]

end HMat.Graded

variable [SubringClass S ℍ]

variable [StarMemClass S ℍ] {M : QMat ι κ}

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/Defs.lean -/

section

noncomputable section

open scoped TensorProduct

namespace Conjectures.Bsd.SeedEcTower

namespace Tower

variable (T : Tower)

end Tower

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Tower/DiagPart.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower.HMat

variable {ι κ : Type} {A B : HMat ι}

def Diagonal (A : HMat ι) : Prop := ∀ ⦃i j⦄, i ≠ j → A i j = 0

open scoped Classical in

def diagPart (A : HMat ι) : HMat ι where
  mat := QMat.of (fun i j => if i = j then A i j else 0) (by
    obtain ⟨s,t,h⟩ := A.mat.isFinite
    refine ⟨s,t,?_⟩
    intro i j
    split
    · exact fun hz => h hz
    · simp)
  adj_mat := by
    apply QMat.ext
    intro i j
    by_cases h : i = j
    · subst j; simp [star_apply]
    · simp [h, Ne.symm h]

lemma diagPart_apply [DecidableEq ι] (A : HMat ι) (i j) :
    A.diagPart i j = if i = j then A i j else 0 := by
  unfold diagPart
  rw [QMat.of_apply]
  split <;> rfl

@[simp] lemma diagPart_apply_self (A : HMat ι) (i) :
    A.diagPart i i = A i i := by
  classical
  simp [diagPart_apply]

@[simp] lemma diagonal_diagPart (A : HMat ι) :
    A.diagPart.diagonal = A.diagonal := by
  funext i; simp [diagonal]

lemma diagPart_diagonal (A : HMat ι) : A.diagPart.Diagonal := by
  classical
  intro i j h
  simp [diagPart_apply,h]

lemma Diagonal.ext (ha : A.Diagonal) (hb : B.Diagonal)
    (he : ∀ i, A.diagonal i = B.diagonal i) : A = B := by
  apply ext_apply
  intro i j
  by_cases h : i = j
  · subst j
    rw [← coe_diagonal, ← coe_diagonal, he]
  · rw [ha h, hb h]

lemma Diagonal.diagPart (h : A.Diagonal) : A.diagPart = A :=
  (diagPart_diagonal A).ext h (by simp)

@[simp] lemma diagPart_eq_self : A.diagPart = A ↔ A.Diagonal :=
  ⟨fun h => h ▸ diagPart_diagonal A, Diagonal.diagPart⟩

lemma diagPart_eq_diag [Finite ι] (A : HMat ι) :
    A.diagPart = diag A.diagonal := by
  classical
  apply ext_apply
  intro i j
  by_cases h : i = j
  · subst j; simp [QMat.diag_apply]
  · simp [diagPart_apply, QMat.diag_apply, h]

lemma Diagonal.eq_diag [Finite ι] (h : A.Diagonal) :
    A = diag A.diagonal :=
  h.diagPart.symm.trans (diagPart_eq_diag A)

lemma Diagonal.diag [Finite ι] (d : ι → ℝ) : (diag d).Diagonal := by
  classical
  intro i j h
  simp [QMat.diag_apply,h]

lemma Diagonal.diagId (s : Finset ι) : (diagId s).Diagonal := by
  classical
  intro i j h
  simp [QMat.diagId_apply,h]

lemma Diagonal.zero : (0 : HMat ι).Diagonal := fun _ _ _ => rfl

lemma Diagonal.add (ha : A.Diagonal) (hb : B.Diagonal) : (A+B).Diagonal := by
  intro i j h
  simp [ha h,hb h]

lemma Diagonal.smul (h : A.Diagonal) (r : ℝ) : (r • A).Diagonal := by
  intro i j hne
  simp [h hne]

lemma Diagonal.neg (h : A.Diagonal) : (-A).Diagonal := by
  intro i j hne
  simp [h hne]

lemma Diagonal.sub (ha : A.Diagonal) (hb : B.Diagonal) : (A-B).Diagonal := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma Diagonal.sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Diagonal) : (∑ i ∈ s, f i).Diagonal := by
  intro i j hij
  rw [mat_sum, QMat.sum_apply]
  exact Finset.sum_eq_zero fun k hk => h k hk hij

lemma diagPart_nz {i j} (h : A.diagPart i j ≠ 0) : i = j ∧ A i j ≠ 0 := by
  classical
  rw [diagPart_apply] at h
  split at h
  · exact ⟨‹_›,h⟩
  · exact (h rfl).elim

lemma On.diagPart {s} (h : A.On s) : A.diagPart.On s :=
  ⟨fun _ _ hz => h.1 (diagPart_nz hz).2, fun _ _ hz => h.2 (diagPart_nz hz).2⟩

lemma Diagonal.graded {C S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    (h : A.Diagonal) {K : C → S} {c : ι → C}
    (hmem : ∀ i, (A.diagonal i : ℍ) ∈ K (c i)) :
    A.Graded K c := by
  constructor
  · intro i j hz
    by_cases e : i = j
    · rw [e]
    · exact (hz (h e)).elim
  · intro i j
    by_cases e : i = j
    · subst j; rw [← coe_diagonal]; exact hmem i
    · rw [h e]; exact zero_mem _

lemma Graded.diagPart {C S : Type} [SetLike S ℍ] [SubringClass S ℍ]
    {K : C → S} {c : ι → C} (h : A.Graded K c) : A.diagPart.Graded K c :=
  (diagPart_diagonal A).graded fun i => by
    rw [diagonal_diagPart,coe_diagonal]
    exact h.mem i i

lemma diagPart_eq_sum {s} (h : A.On s) :
    A.diagPart = ∑ i ∈ s, A.diagonal i • diagId {i} := by
  classical
  apply (diagPart_diagonal A).ext
  · exact .sum fun i _ => (.smul (.diagId _) _)
  · intro i
    rw [diagonal_diagPart]
    simp only [diagonal, mat_sum, QMat.sum_apply, mat_smul, mat_diagId,
      QMat.smul_apply, QMat.diagId_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [Ne.symm hij]
    · intro hi; simp [h.1.eq_zero hi]

lemma Diagonal.eq_sum {s} (h : A.Diagonal) (hs : A.On s) :
    A = ∑ i ∈ s, A.diagonal i • HMat.diagId {i} :=
  h.diagPart.symm.trans (diagPart_eq_sum hs)

lemma Diagonal.mul_apply (h : A.Diagonal) (M : QMat ι κ) (i j) :
    (A.mat * M) i j = A i i * M i j := by
  rw [QMat.mul_apply, finsum_eq_single _ i]
  intro k hk
  rw [h (Ne.symm hk), zero_mul]

lemma Diagonal.pull (h : A.Diagonal) (P : QMat ι κ)
    (hp : ∀ ⦃i j k⦄, P i j ≠ 0 → P i k ≠ 0 → j = k) :
    (A.pull P).Diagonal := by
  intro j k hjk
  rw [mat_pull, QMat.mul_assoc, QMat.mul_apply]
  have hzero (i : ι) : P.adj j i * (A.mat * P) i k = 0 := by
    rw [QMat.adj_apply, h.mul_apply]
    by_cases hz : P i j = 0
    · simp [hz]
    · have : P i k = 0 := not_ne_iff.mp (fun hn => hjk (hp hz hn))
      simp [this]
  simp only [hzero, finsum_zero]

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from EC/Tower/Integral.lean -/

section

noncomputable section

open scoped Quaternion

open Filter

namespace Conjectures.Bsd.SeedEcTower

variable {g : Prop} {ι κ : Type} {c : ι → Color} {d : κ → Color}

lemma Color.intCoeff_le (c) : intCoeff g c ≤ qIntI := by
  refine (intCoeff_mono (fun _ => trivial) c).trans ?_
  cases c
  · exact qInt_le _
  · rw [intCoeff_true_M]

lemma Color.mem_intCoeff {x : ℍ} {a} : x ∈ intCoeff g a ↔
    x ∈ qIntI ∧ (x.imI ≠ 0 → a = .M ∧ g) := by
  by_cases h : a = .M ∧ g
  · rw [h.1, intCoeff_M h.2]; simp [h.2]
  · have he : intCoeff g a = qInt := by
      cases a
      · rfl
      · exact intCoeff_of_not (fun hg => h ⟨rfl,hg⟩) _
    rw [he, mem_qInt]
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨intCast_mem _ _, by simp⟩
    · rintro ⟨hx,hx'⟩
      obtain ⟨⟨b,hb⟩,_,hj,hk⟩ := mem_qIntI_iff.mp hx
      have hi : x.imI = 0 := not_ne_iff.mp (mt hx' h)
      exact ⟨b,by ext <;> simp [hb,hi,hj,hk]⟩

lemma Color.ofReal_mem_intCoeff {r : ℝ} {a} :
    (r : ℍ) ∈ intCoeff g a ↔ ∃ b : ℤ, (b:ℝ) = r := by
  rw [mem_intCoeff, mem_qIntI_iff]; simp

section

variable {A : QMat ι κ}

lemma QMat.Graded.int_mono {g h : Prop} (hA : A.Integral g c d) (gh : g → h) :
    A.Integral h c d := hA.mono (Color.intCoeff_mono gh)

lemma QMat.Graded.int_re (hA : A.Integral g c d) (i j) :
    ∃ b : ℤ, (b:ℝ) = (A i j).re :=
  (mem_qIntI_iff.mp (Color.intCoeff_le _ (hA.mem i j))).1

lemma QMat.Graded.int_imI (hA : A.Integral g c d) (i j) :
    ∃ b : ℤ, (b:ℝ) = (A i j).imI :=
  (mem_qIntI_iff.mp (Color.intCoeff_le _ (hA.mem i j))).2.1

lemma QMat.Graded.rat_re (hA : A.Graded Color.coeff c d) (i j) :
    ∃ b : ℚ, (b:ℝ) = (A i j).re :=
  (mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hA.mem i j))).1

lemma QMat.Graded.rat_imI (hA : A.Graded Color.coeff c d) (i j) :
    ∃ b : ℚ, (b:ℝ) = (A i j).imI :=
  (mem_qRatI_iff.mp (Color.coeff_le_qRatI _ (hA.mem i j))).2.1

variable {W : HMat ι}

lemma HMat.Graded.int_mono {g h : Prop} (hW : W.Integral g c) (gh : g → h) :
    W.Integral h c := hW.mat.int_mono gh

lemma HMat.Graded.int_diagonal (hW : W.Integral g c) (i) :
    ∃ b : ℤ, (b:ℝ) = W.diagonal i := hW.mat.int_re i i

lemma HMat.Graded.rat_diagonal (hW : W.Graded Color.coeff c) (i) :
    ∃ b : ℚ, (b:ℝ) = W.diagonal i := hW.mat.rat_re i i

end

variable {D : Submonoid ℕ}

namespace QSubring

def denom (K : QSubring) (D : Submonoid ℕ) : QSubring :=
  { carrier := {x | ∃ n ∈ D, n • x ∈ K}
    zero_mem' := ⟨1, one_mem _, by simp⟩
    one_mem' := ⟨1, one_mem _, by simp⟩, add_mem' := by
      rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
      refine ⟨m*n, mul_mem hm hn, ?_⟩
      rw [smul_add]
      refine add_mem ?_ ?_
      · rw [mul_comm, mul_smul]; exact nsmul_mem hx _
      · rw [mul_smul]; exact nsmul_mem hy _
    neg_mem' := by
      rintro x ⟨n,hn,hx⟩
      exact ⟨n,hn,by rw [smul_neg]; exact neg_mem hx⟩
    star_mem' := by
      rintro x ⟨n,hn,hx⟩
      exact ⟨n,hn,by rw [← star_nsmul]; exact star_mem hx⟩
    mul_mem' := by
      rintro x y ⟨m,hm,hx⟩ ⟨n,hn,hy⟩
      refine ⟨m*n, mul_mem hm hn, ?_⟩
      rw [mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
      exact mul_mem hx hy }

lemma le_denom (K : QSubring) (D : Submonoid ℕ) : K ≤ K.denom D :=
  fun _ hx => ⟨1,one_mem _,by rwa [one_smul]⟩

lemma common_denom {α : Type*} (s : Finset α) (x : α → ℍ) (K : α → QSubring)
    (h : ∀ i ∈ s, x i ∈ (K i).denom D) : ∃ n ∈ D, ∀ i ∈ s, n • x i ∈ K i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_mem _,by simp⟩
  | @insert i s hi ih =>
      obtain ⟨m,hm,hx⟩ := h i (Finset.mem_insert_self ..)
      obtain ⟨n,hn,hx'⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
      refine ⟨m*n,mul_mem hm hn, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [mul_comm,mul_smul]; exact nsmul_mem hx _
      · rw [mul_smul]; exact nsmul_mem (hx' j hj) _

lemma ratCast_mem_denom (K : QSubring) (q : ℚ) (hq : q.den ∈ D) :
    (q : ℍ) ∈ K.denom D := by
  refine ⟨q.den,hq,?_⟩
  have : q.den • (q:ℍ) = q.num := by
    simpa only [nsmul_eq_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast]
      using congrArg (fun r : ℚ => (r:ℍ)) (Rat.den_mul_eq_num q)
  rw [this]
  exact intCast_mem _ _

lemma qRat_subset_denom (K : QSubring) :
    (qRat : Set ℍ) ⊆ K.denom (nonZeroDivisors ℕ) := by
  rintro x ⟨q,rfl⟩
  exact ratCast_mem_denom _ q (mem_nonZeroDivisors_iff_ne_zero.mpr q.den_ne_zero)

lemma qRatI_subset_denom :
    (qRatI : Set ℍ) ⊆ qIntI.denom (nonZeroDivisors ℕ) := by
  intro x hx
  obtain ⟨a,b,rfl⟩ := mem_qRatI.mp hx
  exact add_mem (qRat_subset_denom _ (mem_qRat.mpr ⟨_,rfl⟩))
    (mul_mem (qRat_subset_denom _ (mem_qRat.mpr ⟨_,rfl⟩)) (le_denom _ _ qi_mem_qIntI))

end QSubring

lemma Color.coeff_subset_denom (a : Color) :
    (a.coeff : Set ℍ) ⊆ (intCoeff True a).denom (nonZeroDivisors ℕ) := by
  cases a
  · exact QSubring.qRat_subset_denom _
  · rw [intCoeff_true_M]
    exact QSubring.qRatI_subset_denom

namespace QMat.Graded

variable {A : QMat ι κ}

lemma clear_denom {C : Type} {K : C → QSubring} {c : ι → C} {d : κ → C}
    (h : A.Graded (fun a => (K a).denom D) c d) :
    ∃ n ∈ D, (n • A).Graded K c d := by
  obtain ⟨s,t,hst⟩ := A.isFinite
  obtain ⟨n,hn,he⟩ := QSubring.common_denom (D := D) (s ×ˢ t)
    (fun ij => A ij.1 ij.2) (fun ij => K (c ij.1)) (fun _ _ => h.mem _ _)
  refine ⟨n,hn,(h.nsmul n).color,fun i j => ?_⟩
  by_cases hz : A i j = 0
  · simp [hz]
  · exact he (i,j) (Finset.mem_product.mpr (hst hz))

lemma eventually_clear {C : Type} {K : C → QSubring} {c : ι → C} {d : κ → C}
    (h : A.Graded (fun a => (K a).denom (nonZeroDivisors ℕ)) c d) :
    ∀ᶠ n in divFilter, (n • A).Graded K c d := by
  obtain ⟨m,hm,hA⟩ := h.clear_denom
  refine eventually_divFilter.mpr
    ⟨m, Nat.pos_of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hm), ?_⟩
  rintro n _ ⟨k,rfl⟩
  rw [mul_comm,← smul_smul]
  exact hA.nsmul _

lemma eventually_integral (h : A.Graded Color.coeff c d) :
    ∀ᶠ n in divFilter, (n • A).Integral True c d :=
  eventually_clear (h.mono Color.coeff_subset_denom)

lemma graded_qRat (h : A.Graded Color.coeff c d) (hr : A.EntriesIn qReal) :
    A.Graded (fun _ => Conjectures.Bsd.SeedEcTower.qRat) c d := by
  refine ⟨h.color,fun i j => ?_⟩
  rw [eq_qRatH_inf]
  exact ⟨qRatI_le_qRatH (Color.coeff_le_qRatI _ (h.mem i j)), hr i j⟩

lemma eventually_integral_real (h : A.Graded Color.coeff c d) (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Integral False c d :=
  eventually_clear ((h.graded_qRat hr).mono fun _ => QSubring.qRat_subset_denom _)

end QMat.Graded

namespace HMat.Graded

variable {A : HMat ι}

lemma graded_qRat (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    A.Graded (fun _ => Conjectures.Bsd.SeedEcTower.qRat) c := h.mat.graded_qRat hr

lemma eventually_integral (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, (n • A).Integral True c := h.mat.eventually_integral

lemma eventually_integral_real (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Integral False c := h.mat.eventually_integral_real hr

end HMat.Graded

end Conjectures.Bsd.SeedEcTower

end

end




/- Adapted from EC/Tower/Countable.lean -/

section

noncomputable section

open scoped Quaternion

namespace Conjectures.Bsd.SeedEcTower

instance : Countable qRatH := by
  let f (v : ℚ × ℚ × ℚ × ℚ) : ℍ := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩
  have h : (qRatH : Set ℍ) ⊆ Set.range f := by
    intro x hx
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩,⟨d,hd⟩⟩ := mem_qRatH.mp hx
    exact ⟨(a,b,c,d), by ext <;> assumption⟩
  exact ((Set.countable_range f).mono h).to_subtype

instance : Countable qRatI :=
  (Set.countable_coe_iff.mp (show Countable qRatH from inferInstance) |>.mono
    qRatI_le_qRatH).to_subtype

instance : Countable qRat :=
  (Set.countable_coe_iff.mp (show Countable qRatH from inferInstance) |>.mono
    (qRat_le _)).to_subtype

instance (a : Color) : Countable a.coeff := by
  cases a
  · exact inferInstanceAs (Countable qRat)
  · exact inferInstanceAs (Countable qRatI)

instance (g : Prop) (a : Color) : Countable (Color.intCoeff g a) :=
  (Set.countable_coe_iff.mp (show Countable a.coeff from inferInstance) |>.mono
    (Color.intCoeff_subset a)).to_subtype

variable {ι κ C S : Type} [Countable ι] [Countable κ] [SetLike S ℍ]

namespace QMat

lemma countable_of_entries {P : QMat ι κ → Prop} (K : ι → κ → Set ℍ)
    [∀ i j, Countable (K i j)] (h : ∀ A, P A → ∀ i j, A i j ∈ K i j) :
    Countable {A // P A} := by
  let U (s : Finset ι) (t : Finset κ) :=
    {A | P A ∧ ∀ ⦃i j⦄, A i j ≠ 0 → i ∈ s ∧ j ∈ t}
  have hu s t : (U s t).Countable := by
    let f (A : U s t) (i : s) (j : t) : K i j :=
      ⟨A.val i j, h _ A.property.1 _ _⟩
    refine Set.countable_coe_iff.mp (Function.Injective.countable (f := f) ?_)
    intro A B e
    apply Subtype.ext
    apply QMat.ext
    intro i j
    by_cases he : i ∈ s ∧ j ∈ t
    · exact congrArg Subtype.val (congrFun (congrFun e ⟨i,he.1⟩) ⟨j,he.2⟩)
    · have hz (A : U s t) : A.val i j = 0 :=
        not_ne_iff.mp fun hn => he (A.property.2 hn)
      exact (hz A).trans (hz B).symm
  have hc := Set.countable_iUnion fun s => Set.countable_iUnion fun t => hu s t
  refine (hc.mono (s₁ := {A | P A}) ?_).to_subtype
  intro A hA
  obtain ⟨s,t,hst⟩ := A.isFinite
  exact Set.mem_iUnion₂.mpr ⟨s,t,hA,hst⟩

instance (K : S) [Countable K] :
    Countable {A : QMat ι κ // A.EntriesIn K} :=
  countable_of_entries (fun _ _ => K) (fun _ h => h)

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C) (d : κ → C) :
    Countable {A : QMat ι κ // A.Graded K c d} :=
  countable_of_entries (fun i _ => K (c i)) (fun _ h => h.mem)

lemma countable_allowed : {A : QMat ℕ ℕ | A.Allowed}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {A // Allowed A}))

lemma countable_ray (a : Color) : {x : QRow ℕ | x.Ray a}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {x // Ray x a}))

end QMat

namespace HMat

omit [Countable ι] in

lemma countable_of_mat {P : HMat ι → Prop} (Q : QMat ι ι → Prop) [Countable {A // Q A}]
    (h : ∀ A, P A → Q A.mat) : Countable {A // P A} :=
  Function.Injective.countable (f := fun A => (⟨_,h _ A.property⟩ : {B // Q B}))
    (fun _ _ e => Subtype.ext (HMat.ext (congrArg Subtype.val e)))

instance (K : S) [Countable K] : Countable {A : HMat ι // A.EntriesIn K} :=
  countable_of_mat (fun B => B.EntriesIn K) fun _ h => h

instance (K : C → S) [∀ i, Countable (K i)] (c : ι → C) :
    Countable {A : HMat ι // A.Graded K c} :=
  countable_of_mat (fun B => B.Graded K c c) fun _ h => h

lemma countable_allowed : {A : HMat ℕ | A.Allowed}.Countable :=
  Set.countable_coe_iff.mp (inferInstanceAs (Countable {A // Allowed A}))

lemma countable_width (s : Finset ℕ) : {A | Width A s}.Countable :=
  countable_allowed.mono fun _ h => h.allowed

instance (s : Finset ℕ) : Countable {A // Width A s} :=
  (countable_width s).to_subtype

end HMat

end Conjectures.Bsd.SeedEcTower

end

end
/- Adapted from EC/Tower/Levels.lean -/

section

noncomputable section

open Filter

namespace Conjectures.Bsd.SeedEcTower.Tower

variable {T : Tower} [T.Levels] {D : ℕ} {W : HMat ℕ} {s : T.A}

end Conjectures.Bsd.SeedEcTower.Tower

end

end


/- Adapted from EC/Tower/RenDefs.lean -/

section

namespace Conjectures.Bsd.SeedEcTower.Tower

open Filter

private lemma linear_limit {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    (F : Filter ι) [F.NeBot] (p : ι → V →ₗ[K] V) :
    ∃ L : V →ₗ[K] V, ∀ a b, (∀ᶠ i in F, p i a = b) → L a = b := by
  let c : V →ₗ[K] F.Germ V :=
    { toFun := fun x => ↑(fun _ : ι => x)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hc : Function.Injective c := by
    intro a b e
    exact (Germ.coe_eq.mp e).exists.choose_spec
  obtain ⟨g,hg⟩ := c.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot_of_injective hc)
  let q : (ι → V) →ₗ[K] F.Germ V :=
    { toFun := fun x => ↑x
      map_add' := Germ.coe_add
      map_smul' := Germ.coe_smul }
  refine ⟨g.comp (q.comp (LinearMap.pi p)), fun a b e => ?_⟩
  have he : q (LinearMap.pi p a) = c b := Germ.coe_eq.mpr e
  rw [LinearMap.comp_apply, LinearMap.comp_apply, he,
    ← LinearMap.comp_apply, hg, LinearMap.id_apply]

lemma ren_eq_of_eventually {T : Tower} {f : ℕ → ℕ} {a b : T.A}
    (h : ∀ᶠ I in atTop, T.pull (.selectOn I (fixColor f)) a = b) :
    T.ren f a = b :=
  (linear_limit atTop (fun I =>
    (T.pull (.selectOn I (fixColor f))).toLinearMap)).choose_spec a b h

end Conjectures.Bsd.SeedEcTower.Tower

end


/- Adapted from EC/Tower/Standard.lean -/

section

noncomputable section

open scoped Quaternion

open Filter

namespace Conjectures.Bsd.SeedEcTower.HMat

variable {ι κ : Type} {g : Prop} {c : ι → Color} {d : κ → Color} {A B : HMat ι}

namespace Doubled

lemma zero : (0 : HMat ι).Doubled g c := ⟨by rw [smul_zero]; exact .zero⟩

lemma add (ha : A.Doubled g c) (hb : B.Doubled g c) : (A+B).Doubled g c :=
  ⟨by rw [smul_add]; exact ha.half.add hb.half⟩

lemma neg (h : A.Doubled g c) : (-A).Doubled g c :=
  ⟨by rw [smul_neg]; exact h.half.neg⟩

lemma sub (ha : A.Doubled g c) (hb : B.Doubled g c) : (A-B).Doubled g c := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

lemma nsmul (h : A.Doubled g c) (n : ℕ) : (n • A).Doubled g c :=
  ⟨by rw [smul_comm]; exact h.half.nsmul _⟩

lemma zsmul (h : A.Doubled g c) (n : ℤ) : (n • A).Doubled g c :=
  ⟨by rw [smul_comm]; exact h.half.zsmul _⟩

lemma sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Doubled g c) :
    (∑ i ∈ s, f i).Doubled g c :=
  ⟨by rw [Finset.smul_sum]; exact .sum fun i hi => (h i hi).half⟩

lemma mono {p : Prop} (h : A.Doubled g c) (hp : g → p) :
    A.Doubled p c := ⟨h.half.int_mono hp⟩

lemma integral (h : A.Doubled g c) : A.Integral g c := by
  have h' := h.half.add h.half
  rw [← add_smul, show (2:ℝ)⁻¹ + 2⁻¹ = 1 by norm_num, one_smul] at h'
  exact h'

lemma standard (h : A.Doubled g c) : A.Standard g c :=
  ⟨h.integral, fun i j _ => h.half.mem i j⟩

lemma pull {P : QMat ι κ} (h : A.Doubled g c) (hp : P.Integral g c d) :
    (A.pull P).Doubled g d := by
  have e : (2:ℝ)⁻¹ • A.pull P = ((2:ℝ)⁻¹ • A).pull P := by
    apply ext
    simp
  exact ⟨by rw [e]; exact h.half.pull hp⟩

lemma push {P : QMat κ ι} (h : A.Doubled g c) (hp : P.Integral g d c) :
    (A.push P).Doubled g d := by
  have e : A.push P = A.pull P.adj := by
    apply ext
    simp
  rw [e]; exact h.pull hp.adj

lemma select [Finite κ] {f : κ → ι} (h : A.Doubled g c) (hf : ∀ i, c (f i) = d i) :
    (A.select f).Doubled g d := h.push (.select hf)

lemma restr (h : A.Doubled g c) (s : Finset ι) :
    (A.restr s).Doubled g (fun i => c i) := by
  unfold HMat.restr
  exact h.select fun _ => rfl

end Doubled

lemma doubled_two_smul_iff : ((2:ℕ) • A).Doubled g c ↔ A.Integral g c := by
  have e : (2:ℝ)⁻¹ • ((2:ℕ) • A) = A := by
    rw [two_smul ℕ, ← two_smul ℝ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]
  exact ⟨fun h => (e ▸ h.half : A.Integral g c), fun h => ⟨by rwa [e]⟩⟩

lemma Graded.doubled (h : A.Integral g c) :
    ((2:ℕ) • A).Doubled g c := doubled_two_smul_iff.mpr h

namespace Standard

lemma zero : (0 : HMat ι).Standard g c := Doubled.zero.standard

lemma add (ha : A.Standard g c) (hb : B.Standard g c) : (A+B).Standard g c :=
  ⟨ha.integral.add hb.integral, fun _ _ hij => by
    rw [mat_add, QMat.add_apply, smul_add]
    exact add_mem (ha.offdiag hij) (hb.offdiag hij)⟩

lemma neg (h : A.Standard g c) : (-A).Standard g c :=
  ⟨h.integral.neg, fun _ _ hij => by
    rw [mat_neg, QMat.neg_apply, smul_neg]
    exact neg_mem (h.offdiag hij)⟩

lemma sub (ha : A.Standard g c) (hb : B.Standard g c) : (A-B).Standard g c := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

def addSubgroup (g : Prop) (c : ι → Color) : AddSubgroup (HMat ι) :=
  { carrier := {A | A.Standard g c}, add_mem' := add, zero_mem' := zero, neg_mem' := neg }

lemma nsmul (h : A.Standard g c) (n : ℕ) : (n • A).Standard g c :=
  (addSubgroup g c).nsmul_mem h n

lemma zsmul (h : A.Standard g c) (n : ℤ) : (n • A).Standard g c :=
  (addSubgroup g c).zsmul_mem h n

lemma sum {α : Type*} {s : Finset α} {f : α → HMat ι}
    (h : ∀ i ∈ s, (f i).Standard g c) :
    (∑ i ∈ s, f i).Standard g c :=
  (addSubgroup g c).sum_mem h

lemma mono {p : Prop} (h : A.Standard g c) (hp : g → p) :
    A.Standard p c :=
  ⟨h.integral.int_mono hp, fun _ _ hij => Color.intCoeff_mono hp _ (h.offdiag hij)⟩

lemma of_diagonal (h : A.Integral g c) (hd : A.Diagonal) :
    A.Standard g c :=
  ⟨h, fun _ _ hij => by rw [hd hij, smul_zero]; exact zero_mem _⟩

lemma diagId (s : Finset ι) : (diagId s).Standard g c :=
  of_diagonal (.diagId _) (.diagId _)

lemma diag [Finite ι] (f : ι → ℤ) : (diag (fun i => (f i:ℝ))).Standard g c :=
  of_diagonal (.diag (fun _ => Color.ofReal_mem_intCoeff.mpr ⟨_,rfl⟩)) (.diag _)

lemma diagPart (h : A.Standard g c) : A.diagPart.Standard g c :=
  of_diagonal h.integral.diagPart (diagPart_diagonal _)

lemma doubled_of_zero_diagonal (h : A.Standard g c) (hz : ∀ i, A i i = 0) :
    A.Doubled g c := by
  refine ⟨⟨fun i j hij => h.integral.color ?_, fun i j => ?_⟩⟩
  · exact fun h0 => hij (by rw [mat_smul, QMat.smul_apply, h0, smul_zero])
  · by_cases he : i = j
    · rw [he, mat_smul, QMat.smul_apply, hz, smul_zero]
      exact zero_mem _
    · exact h.offdiag he

lemma sub_diagPart (h : A.Standard g c) : (A - A.diagPart).Doubled g c :=
  (h.sub h.diagPart).doubled_of_zero_diagonal (by simp)

lemma pull {P : QMat ι κ} (h : A.Standard g c) (hp : P.Integral g c d)
    (hs : ∀ ⦃i j k⦄, P i j ≠ 0 → P i k ≠ 0 → j = k) :
    (A.pull P).Standard g d := by
  have he : A.pull P = (A - A.diagPart).pull P + A.diagPart.pull P := by
    apply ext
    simp [sub_eq_add_neg, QMat.add_mul, QMat.mul_add]
  rw [he]
  exact (h.sub_diagPart.pull hp).standard.add
    (of_diagonal (h.integral.diagPart.pull hp) ((diagPart_diagonal _).pull _ hs))

lemma pull_select [Finite ι] {f : ι → κ} (h : A.Standard g c) (hf : ∀ i, d (f i) = c i) :
    (A.pull (.select f)).Standard g d := by
  classical
  apply h.pull (.select hf)
  intro i j k hj hk
  have hj' : f i = j := Classical.byContradiction fun h => hj (by simp [QMat.select_apply,h])
  have hk' : f i = k := Classical.byContradiction fun h => hk (by simp [QMat.select_apply,h])
  exact hj'.symm.trans hk'

lemma select [Finite κ] {f : κ → ι} (h : A.Standard g c)
    (hf : ∀ i, c (f i) = d i) (hi : Function.Injective f) :
    (A.select f).Standard g d := by
  refine ⟨h.integral.select hf, fun i j hij => ?_⟩
  simpa [hf] using h.offdiag (hi.ne hij)

lemma restr (h : A.Standard g c) (s : Finset ι) :
    (A.restr s).Standard g (fun i => c i) := by
  unfold HMat.restr
  exact h.select (fun _ => rfl) Subtype.val_injective

end Standard

lemma eventually_doubled_of_eventually_integral
    (h : ∀ᶠ n in divFilter, (n • A).Integral g c) :
    ∀ᶠ n in divFilter, (n • A).Doubled g c := by
  obtain ⟨n,hn,ha⟩ := eventually_divFilter.mp h
  filter_upwards [divFilter.eventually_dvd (show 0 < 2*n by omega)]
    with m hm
  obtain ⟨k,rfl⟩ := hm
  rw [Nat.mul_comm _ k, mul_smul, mul_smul]
  exact (ha n hn (dvd_refl n)).doubled.nsmul _

lemma Graded.eventually_doubled (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, (n • A).Doubled True c :=
  eventually_doubled_of_eventually_integral h.eventually_integral

lemma Graded.eventually_doubled_real (h : A.Graded Color.coeff c) (hr : A.EntriesIn qReal) :
    ∀ᶠ n in divFilter, (n • A).Doubled False c :=
  eventually_doubled_of_eventually_integral (h.eventually_integral_real hr)

lemma Graded.eventually_doubled_sq (h : A.Graded Color.coeff c) :
    ∀ᶠ n in divFilter, ((n ^ 2) • A).Doubled True c := by
  filter_upwards [h.eventually_doubled] with n hn
  rw [pow_two,mul_smul]
  exact hn.nsmul _

lemma graded_of_nsmul {n : ℕ} (hn : 0 < n)
    (h : (n • A).Graded Color.coeff c) :
    A.Graded Color.coeff c := by
  have h' := h.rat_smul (n:ℚ)⁻¹
  rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul] at h'

lemma Standard.coeff {n : ℕ} (h : (n • A).Standard g c) (hn : 0 < n) :
    A.Graded Color.coeff c :=
  graded_of_nsmul hn h.integral.coeff

end Conjectures.Bsd.SeedEcTower.HMat

end

end


/- Adapted from EC/Tower/Basic.lean -/

section

noncomputable section

open scoped TensorProduct

namespace Conjectures.Bsd.SeedEcTower.Tower

variable {T : Tower} {W V : HMat ℕ} {s t : T.A}

section Basic

variable [T.BasicLaws]

lemma mem_H_zero : s ∈ T.H 0 ↔ ∃ x : KB, algebraMap KB T.A x = s := by
  rw [T.H_zero, Submodule.mem_one]

lemma scalar_mem (x : KB) : algebraMap KB T.A x ∈ T.H 0 :=
  T.mem_H_zero.mpr ⟨x,rfl⟩

lemma one_mem : (1 : T.A) ∈ T.H 0 := by simpa using T.scalar_mem 1

lemma H_mul_le (W V : HMat ℕ) : T.H W * T.H V ≤ T.H (W+V) :=
  Submodule.mul_le.mpr fun _ hs _ ht => T.mul_mem hs ht

lemma pow_mem (hs : s ∈ T.H W) (n : ℕ) : s ^ n ∈ T.H (n • W) := by
  induction n with
  | zero => simpa using T.one_mem
  | succ n ih => rw [pow_succ, succ_nsmul]; exact T.mul_mem ih hs

lemma prod_mem {ι : Type*} {I : Finset ι} {s : ι → T.A} {W : ι → HMat ℕ}
    (h : ∀ i ∈ I, s i ∈ T.H (W i)) :
    ∏ i ∈ I, s i ∈ T.H (∑ i ∈ I, W i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using T.one_mem
  | @insert i I hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact T.mul_mem (h i (Finset.mem_insert_self ..))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma allowed_of_ne_bot (h : T.H W ≠ ⊥) : W.Allowed :=
  let ⟨_,hs,nz⟩ := (Submodule.exists_mem_ne_zero_of_ne_bot h)
  T.allowed hs nz

lemma H_eq_bot (h : ¬W.Allowed) : T.H W = ⊥ :=
  not_ne_iff.mp (mt T.allowed_of_ne_bot h)

lemma pts_nonempty : T.pts.Nonempty := by
  by_contra! h
  exact (one_ne_zero : (1:T.A) ≠ 0) (T.pts_ext (by simp [h]))

end Basic

lemma nonneg_of_ne_bot [T.Laws] (h : T.H W ≠ ⊥) : 0 ≤ W :=
  let ⟨_,hs,nz⟩ := (Submodule.exists_mem_ne_zero_of_ne_bot h)
  T.nonneg hs nz

lemma H_eq_bot_of_not_nonneg [T.Laws] (h : ¬0 ≤ W) : T.H W = ⊥ :=
  not_ne_iff.mp (mt T.nonneg_of_ne_bot h)

section Kunneth

variable [T.BasicLaws] {I J : Finset ℕ}

def kunneth (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J) :
    ((T.H W) ⊗[KB] (T.H V)) ≃ₗ[KB] T.H (W+V) :=
  (LinearEquiv.ofInjective (T.tensorMul W V) (T.tensorMul_injective hW hV h)).trans
    (LinearEquiv.ofEq _ _ (T.tensorMul_range hW hV h))

lemma coe_kunneth (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J) (x) :
    (T.kunneth hW hV h x : T.A) = T.tensorMul W V x := rfl

@[simp] lemma kunneth_tmul (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    (x : T.H W) (y : T.H V) :
    (T.kunneth hW hV h (x ⊗ₜ y) : T.A) = (x : T.A) * y := T.tensorMul_tmul x y

lemma kunneth_symm_mul (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    (hs : s ∈ T.H W) (ht : t ∈ T.H V) :
    (T.kunneth hW hV h).symm ⟨s*t, T.mul_mem hs ht⟩ = ⟨s,hs⟩ ⊗ₜ ⟨t,ht⟩ := by
  apply (T.kunneth hW hV h).injective
  rw [LinearEquiv.apply_symm_apply]
  exact Subtype.ext (T.kunneth_tmul hW hV h ⟨s,hs⟩ ⟨t,ht⟩).symm

lemma kunneth_induction (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    {motive : ∀ x : T.A, x ∈ T.H (W+V) → Prop} {x} (hx : x ∈ T.H (W+V))
    (mul : ∀ s t (hs : s ∈ T.H W) (ht : t ∈ T.H V), motive (s*t) (T.mul_mem hs ht))
    (add : ∀ x y hx hy, motive x hx → motive y hy → motive (x+y) (add_mem hx hy)) :
    motive x hx := by
  let e := T.kunneth hW hV h
  suffices ∀ z, motive (e z) (e z).property by
    obtain ⟨z,hz⟩ := e.surjective ⟨x,hx⟩
    simpa only [hz] using this z
  intro z
  induction z using TensorProduct.inductionWithZero with
  | zero => simpa using mul 0 0 (zero_mem _) (zero_mem _)
  | tmul s t => simpa [e] using mul s t s.property t.property
  | add a b ha hb => simpa using add _ _ _ _ ha hb

lemma H_add (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J) :
    T.H (W+V) = T.H W * T.H V := by
  refine le_antisymm (fun x hx => ?_) (T.H_mul_le ..)
  refine T.kunneth_induction hW hV h (motive := fun x _ => x ∈ T.H W * T.H V) hx ?_ ?_
  · exact fun _ _ hs ht => Submodule.mul_mem_mul hs ht
  · exact fun _ _ _ _ a b => add_mem a b

lemma kunneth_lift (hW : W.Width I) (hV : V.Width J) (h : Disjoint I J)
    {G : Type*} [AddCommGroup G] (f : T.A → T.A → G)
    (hL : ∀ a ∈ T.H W, ∀ b ∈ T.H W, ∀ c ∈ T.H V, f (a+b) c = f a c + f b c)
    (hR : ∀ a ∈ T.H W, ∀ b ∈ T.H V, ∀ c ∈ T.H V, f a (b+c) = f a b + f a c)
    (hB : ∀ (r : KB), ∀ a ∈ T.H W, ∀ b ∈ T.H V, f (r • a) b = f a (r • b)) :
    ∃ g : T.A →+ G, ∀ a ∈ T.H W, ∀ b ∈ T.H V, g (a*b) = f a b := by
  let f₀ (a : T.H W) : T.H V →+ G := AddMonoidHom.mk' (fun b => f a b)
    (fun b c => hR a a.property b b.property c c.property)
  let f₁ : T.H W →+ T.H V →+ G := AddMonoidHom.mk' f₀
    fun a b => AddMonoidHom.ext fun c => hL a a.property b b.property c c.property
  let f₂ := TensorProduct.liftAddHom (R := KB) f₁
    (fun r a b => hB r a a.property b b.property)
  obtain ⟨j,hj⟩ := LinearMap.exists_leftInverse_of_injective
    (K := KB) (V := T.H W ⊗[KB] T.H V) (V' := T.A) (T.tensorMul W V)
    (LinearMap.ker_eq_bot_of_injective (T.tensorMul_injective hW hV h))
  refine ⟨f₂.comp j.toAddMonoidHom, fun a ha b hb => ?_⟩
  let x : T.H W := ⟨a,ha⟩
  let y : T.H V := ⟨b,hb⟩
  change f₂ (j ((x:T.A) * y)) = f₁ x y
  rw [← T.tensorMul_tmul, ← LinearMap.comp_apply, hj, LinearMap.id_apply]
  exact TensorProduct.liftAddHom_tmul ..

end Kunneth

namespace Bpf

lemma symm (h : T.Bpf s t) : T.Bpf t s := fun p hp => (h p hp).symm

lemma one_right : T.Bpf s 1 := fun _ _ => Or.inr (by simp)

lemma one_left : T.Bpf 1 t := one_right.symm

lemma mul_left {u : T.A} (hs : T.Bpf s u) (ht : T.Bpf t u) : T.Bpf (s*t) u := by
  intro p hp
  by_cases h : p u ≠ 0
  · exact Or.inr h
  · left
    rw [map_mul]
    exact mul_ne_zero ((hs p hp).resolve_right h) ((ht p hp).resolve_right h)

lemma mul_right {u : T.A} (hs : T.Bpf u s) (ht : T.Bpf u t) : T.Bpf u (s*t) :=
  (hs.symm.mul_left ht.symm).symm

lemma pow_left (h : T.Bpf s t) (n : ℕ) : T.Bpf (s ^ n) t := by
  intro p hp
  rw [map_pow]
  exact (h p hp).imp (pow_ne_zero _) id

lemma pow_right (h : T.Bpf s t) (n : ℕ) : T.Bpf s (t ^ n) :=
  (h.symm.pow_left n).symm

lemma pow (h : T.Bpf s t) (n : ℕ) : T.Bpf (s ^ n) (t ^ n) :=
  (h.pow_left n).pow_right n

variable [T.BasicLaws]

lemma ne (h : T.Bpf s t) : s ≠ 0 ∨ t ≠ 0 := by
  obtain ⟨p,hp⟩ := T.pts_nonempty
  exact (h p hp).imp (fun hn hz => hn (hz ▸ map_zero p))
    (fun hn hz => hn (hz ▸ map_zero p))

lemma cancel {a b : T.A} (h : T.Bpf s t) (hs : s*a = s*b) (ht : t*a = t*b) :
    a = b := by
  apply T.pts_ext
  intro p hp
  rcases h p hp with hn | hn
  · exact mul_left_cancel₀ hn (by simpa using congrArg p hs)
  · exact mul_left_cancel₀ hn (by simpa using congrArg p ht)

lemma pull {P : QMat ℕ ℕ} (h : T.Bpf s t) (hP : P.Allowed) :
    T.Bpf (T.pull P s) (T.pull P t) := fun _ hp => h _ (T.pull_pts hP hp)

end Bpf

namespace Pencil

lemma symm (h : T.Pencil W s t) : T.Pencil W t s :=
  ⟨h.right, h.left, h.bpf.symm⟩

section Basic

variable [T.BasicLaws]

lemma ne (h : T.Pencil W s t) : s ≠ 0 ∨ t ≠ 0 := h.bpf.ne

lemma allowed (h : T.Pencil W s t) : W.Allowed :=
  h.ne.elim (T.allowed h.left) (T.allowed h.right)

lemma pow (h : T.Pencil W s t) (n : ℕ) : T.Pencil (n • W) (s ^ n) (t ^ n) :=
  ⟨T.pow_mem h.left n, T.pow_mem h.right n, h.bpf.pow n⟩

lemma pull {P : QMat ℕ ℕ} (h : T.Pencil W s t) (hP : P.Allowed) :
    T.Pencil (W.pull P) (T.pull P s) (T.pull P t) :=
  ⟨T.pull_mem hP h.left, T.pull_mem hP h.right, h.bpf.pull hP⟩

lemma zero : T.Pencil 0 1 0 :=
  ⟨T.one_mem, zero_mem _, .one_left⟩

end Basic

variable [T.Laws]

lemma nonneg (h : T.Pencil W s t) : 0 ≤ W :=
  h.ne.elim (T.nonneg h.left) (T.nonneg h.right)

lemma kernel {a b : T.A} (h : T.Pencil W s t) (ha : a ∈ T.H V) (hb : b ∈ T.H V)
    (he : s*b = t*a) : ∃ u ∈ T.H (V-W), a = s*u ∧ b = t*u :=
  T.pencil_kernel h ha hb he

lemma lift {a : T.A} (h : T.Pencil W s t) (hw : W.Step) (ha : a ∈ T.H V)
    (hr : ∃ r : ℝ, 2 < r ∧ r • W ≤ V) :
    ∃ u ∈ T.H (V-W), ∃ v ∈ T.H (V-W), a = s*u + t*v :=
  T.pencil_lift h hw ha hr

end Pencil

lemma sx_pencil [T.BasicLaws] (i : ℕ) :
    T.Pencil ((2:ℕ) • HMat.diagId {i}) (T.sx i) (T.sz i ^ 2) :=
  ⟨T.sx_mem i, T.pow_mem (T.sz_mem i) 2, (T.sx_bpf i).pow_right 2⟩

lemma sy_pencil [T.BasicLaws] (i : ℕ) :
    T.Pencil ((3:ℕ) • HMat.diagId {i}) (T.sy i) (T.sz i ^ 3) :=
  ⟨T.sy_mem i, T.pow_mem (T.sz_mem i) 3, (T.sy_bpf i).pow_right 3⟩

end Conjectures.Bsd.SeedEcTower.Tower

end

end


/- Adapted from EC/Width/Canon.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open CategoryTheory Space

variable {A B : Type} [CommRing A] [CommRing B]

variable {X Y Z : Space A} {ι : Type*}

namespace Space

end Space

namespace Line

theorem base_pull (φ : A →+* B) (f : Y ⟶ X) (L : Line X) :
    (L.pull f).base φ = (L.base φ).pull (f.base φ) := rfl

theorem pull_sum (f : Y ⟶ X) (s : Finset ι) (L : ι → Line X) :
    (∑ i ∈ s, L i).pull f = ∑ i ∈ s, (L i).pull f := map_sum (pullAdd f) L s

theorem base_sum (φ : A →+* B) (s : Finset ι) (L : ι → Line X) :
    (∑ i ∈ s, L i).base φ = ∑ i ∈ s, (L i).base φ := map_sum (baseAdd φ) L s

variable {L M N : Line X} {o : pt A ⟶ X} {f : Y ⟶ X} {P Q : Line Y} {y : pt A ⟶ Y} {s t : X.Fn}

namespace Rigid

variable [X.ProperConnected]

end Rigid

open scoped Classical in

@[simp] theorem canon_isUnit_apply (L : Line X) (o : pt A ⟶ X) {R} (x : X R) :
    IsUnit (L.canon o x) := (L.canon_isUnit o).map (Fn.eval x)

@[simp] theorem canon_comap_basepoint (L : Line X) (o : pt A ⟶ X) :
    o.comap (L.canon o) = 1 := by
  by_cases h : L.Ready o
  · exact h.rigid.comap_eq
  simp [canon_of_not_ready h]

@[simp] theorem canon_basepoint (L : Line X) (o : pt A ⟶ X) {R} (x : pt A R) :
    L.canon o (o x) = 1 :=
  congrArg (Fn.eval x) (L.canon_comap_basepoint o)

@[simp] theorem canonUnit_val (L : Line X) (o : pt A ⟶ X) :
    (L.canonUnit o).val = L.canon o := rfl

theorem Ready.canon_mem (h : L.Ready o) : L.canon o ∈ L.sects := h.rigid.mem

theorem canon_mem_iff : L.canon o ∈ L.sects ↔ L.Ready o :=
  ⟨fun h => Rigid.ready ⟨h, L.canon_isUnit _, L.canon_comap_basepoint _⟩,
   Ready.canon_mem⟩

theorem Rigid.eq_canon [X.ProperConnected] (h : L.Rigid o s) : s = L.canon o :=
  h.unique h.ready.rigid

namespace Ready

theorem sub (h : L.Ready o) (k : M.Ready o) : (L-M).Ready o := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem sum {S : Finset ι} {L : ι → Line X}
    (h : ∀ i ∈ S, (L i).Ready o) : (∑ i ∈ S, L i).Ready o :=
  (Rigid.prod fun i hi => (h i hi).rigid).ready

theorem canon_mul_mem_iff (h : (M-L).Ready o) :
    (M-L).canon o * s ∈ M.sects ↔ s ∈ L.sects :=
  mul_mem_iff h.canon_mem (canon_isUnit _ _)

theorem comap_canon [Y.ProperConnected] (h : L.Ready o) (f : Y ⟶ X) (hf : y ≫ f = o) :
    f.comap (L.canon o) = (L.pull f).canon y :=
  (h.rigid.comap f hf).eq_canon

variable [X.ProperConnected]

theorem extend_canon (h : L.Ready o) (φ : A →+* B) :
    X.extend φ (L.canon o) = (L.base φ).canon (o.base φ) :=
  (h.rigid.extend φ).eq_canon

theorem canon_add (h : L.Ready o) (k : M.Ready o) :
    (L+M).canon o = L.canon o * M.canon o :=
  (h.rigid.mul k.rigid).eq_canon.symm

theorem canon_trans (h : (M-L).Ready o) (k : (N-M).Ready o) :
    (N-L).canon o = (N-M).canon o * (M-L).canon o :=
  (h.rigid.trans k.rigid).eq_canon.symm

theorem canon_sum {S : Finset ι} {L : ι → Line X}
    (h : ∀ i ∈ S, (L i).Ready o) :
    (∑ i ∈ S, L i).canon o = ∏ i ∈ S, (L i).canon o :=
  (Rigid.prod fun i hi => (h i hi).rigid).eq_canon.symm

theorem canon_nsmul (h : L.Ready o) (n : ℕ) :
    (n • L).canon o = L.canon o ^ n := (h.rigid.pow n).eq_canon.symm

theorem canonUnit_zsmul (h : L.Ready o) (n : ℤ) :
    (n • L).canonUnit o = L.canonUnit o ^ n :=
  Units.ext (h.rigid_unit.zpow n).eq_canon.symm

end Ready

@[simp] theorem ready_neg : (-L).Ready o ↔ L.Ready o :=
  ⟨fun h => neg_neg L ▸ h.neg, Ready.neg⟩

section

variable [X.ProperConnected] (L M) (o)

theorem canon_neg_mul : (-L).canon o * L.canon o = 1 := by
  by_cases h : L.Ready o
  · rw [← h.neg.canon_add h, neg_add_cancel, canon_zero]
  rw [canon_of_not_ready h, canon_of_not_ready (ready_neg.not.mpr h), mul_one]

theorem canon_mul_neg : L.canon o * (-L).canon o = 1 :=
  (mul_comm ..).trans (canon_neg_mul L o)

theorem canonUnit_neg : (-L).canonUnit o = (L.canonUnit o)⁻¹ :=
  eq_inv_of_mul_eq_one_left (Units.ext (canon_neg_mul L o))

theorem canon_mul_symm : (M-L).canon o * (L-M).canon o = 1 := by
  rw [← neg_sub L M, canon_neg_mul]

end

variable {z : pt A ⟶ Z}

section

variable (L f P y s)

theorem cpull_def : L.cpull f P y s = (P - L.pull f).canon y * f.comap s := rfl

theorem cpull_apply {R} (u : Y R) :
    L.cpull f P y s u = (P - L.pull f).canon y u * s (f u) := rfl

theorem cpull_apply_zero_iff {R} (u : Y R) :
    L.cpull f P y s u = 0 ↔ s (f u) = 0 := by
  rw [cpull_apply]
  exact (canon_isUnit_apply _ _ _).mul_right_eq_zero

theorem cpull_apply_isUnit_iff {R} (u : Y R) :
    IsUnit (L.cpull f P y s u) ↔ IsUnit (s (f u)) := by
  rw [cpull_apply]
  exact ⟨isUnit_of_mul_isUnit_right, (canon_isUnit_apply _ _ _).mul⟩

theorem cpull_zero_iff : L.cpull f P y s = 0 ↔ f.comap s = 0 := by
  rw [cpull_def]; exact (canon_isUnit _ _).mul_right_eq_zero

@[simp] theorem cpull_pull : L.cpull f (L.pull f) y s = f.comap s := by
  rw [cpull_def, sub_self, canon_zero, one_mul]

@[simp] theorem cpull_id (o : pt A ⟶ X) : L.cpull (𝟙 X) L o s = s := by
  rw [cpull_def, pull_id, sub_self, canon_zero, one_mul, id_comap]

@[simp] theorem cpull_zero_line : (0 : Line X).cpull f 0 y s = f.comap s := by
  rw [cpull_def, pull_zero, sub_self, canon_zero, one_mul]

end

namespace Ready

theorem cpull_mem_iff (h : (P - L.pull f).Ready y) :
    L.cpull f P y s ∈ P.sects ↔ f.comap s ∈ (L.pull f).sects :=
  h.canon_mul_mem_iff

theorem cpull_mem (h : (P - L.pull f).Ready y) (hs : s ∈ L.sects) :
    L.cpull f P y s ∈ P.sects := h.cpull_mem_iff.mpr (L.comap_mem f hs)

variable {g : Z ⟶ Y} {U : Line Z}

theorem cpull_cpull [Z.ProperConnected]
    (h : (P - L.pull f).Ready y) (k : (U - P.pull g).Ready z)
    (hg : z ≫ g = y) (s : X.Fn) :
    P.cpull g U z (L.cpull f P y s) = L.cpull (g ≫ f) U z s := by
  have e := h.pull g hg
  rw [pull_sub] at e
  rw [cpull_def, cpull_def, cpull_def, map_mul, h.comap_canon g hg,
      pull_sub, pull_comp, e.canon_trans k, comp_comap, mul_assoc]

variable [Y.ProperConnected]

theorem cpull_mul (h : (P - L.pull f).Ready y) (k : (Q - M.pull f).Ready y) (s t : X.Fn) :
    (L + M).cpull f (P + Q) y (s*t) = L.cpull f P y s * M.cpull f Q y t := by
  rw [cpull_def, cpull_def, cpull_def, map_mul, pull_add, add_sub_add_comm,
      h.canon_add k, mul_mul_mul_comm]

theorem cpull_pow (h : (P - L.pull f).Ready y) (s : X.Fn) (n : ℕ) :
    (n • L).cpull f (n • P) y (s ^ n) = (L.cpull f P y s)^n := by
  rw [cpull_def, cpull_def, map_pow, pull_nsmul, ← smul_sub, h.canon_nsmul, mul_pow]

theorem cpull_prod {S : Finset ι} {L : ι → Line X} {P : ι → Line Y}
    (h : ∀ i ∈ S, (P i - (L i).pull f).Ready y) (s : ι → X.Fn) :
    (∑ i ∈ S, L i).cpull f (∑ i ∈ S, P i) y (∏ i ∈ S, s i) =
      ∏ i ∈ S, (L i).cpull f (P i) y (s i) := by
  simp_rw [cpull_def]
  rw [map_prod, pull_sum, ← Finset.sum_sub_distrib, canon_sum h,
      Finset.prod_mul_distrib]

theorem extend_cpull (h : (P - L.pull f).Ready y) (φ : A →+* B) (s : X.Fn) :
    Y.extend φ (L.cpull f P y s) =
      (L.base φ).cpull (f.base φ) (P.base φ) (y.base φ) (X.extend φ s) := by
  erw [cpull_def, cpull_def, root_map_mul, h.extend_canon, base_sub, base_pull, extend_comap]

end Ready

end Line

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/Width/OptI.lean -/

section

section

namespace Conjectures.Bsd.SeedEcTower

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

namespace RootI

variable (i : RootI A)

@[simp] theorem map_val (f : A →+* B) : (i.map f).val = f i.val := rfl

@[simp] theorem map_id : i.map (RingHom.id A) = i := rfl

end RootI

namespace OptI

@[simp] theorem isSome_none : ¬(none : OptI A).isSome := id

@[simp] theorem isSome_some (i : RootI A) : (some i).isSome := trivial

@[simp] theorem get_some (i : RootI A) (h : (some i).isSome) : (some i).get h = i := rfl

variable {I J : OptI A}

@[simp] theorem some_ne_none (i : RootI A) : some i ≠ none :=
  fun h => isSome_none (A := A) (h ▸ isSome_some i)

variable (I)

@[simp] theorem isSome_neg : (-I).isSome ↔ I.isSome := Iff.rfl

@[simp] theorem get_neg (h : I.isSome) : (-I).get h = -(I.get h) := rfl

@[simp] theorem neg_some (i : RootI A) : -(some i) = some (-i) := rfl

@[simp] theorem neg_none : -(none : OptI A) = none := eq_none (isSome_none (A := A))

@[simp] theorem map_isSome (f : A →+* B) : (I.map f).isSome ↔ I.isSome := Iff.rfl

@[simp] theorem map_get (f : A →+* B) (h : I.isSome) :
    (I.map f).get h = (I.get h).map f := rfl

@[simp] theorem none_map (f : A →+* B) : (none : OptI A).map f = none :=
  eq_none (isSome_none (A := A))

@[simp] theorem some_map (f : A →+* B) (i : RootI A) : (some i).map f = some (i.map f) := rfl

@[simp] theorem map_id : I.map (RingHom.id A) = I := rfl

theorem map_injective {f : A →+* B} (hf : Function.Injective f) :
    Function.Injective (fun I : OptI A => I.map f) := by
  intro I J h
  cases I using OptI.cases <;> cases J using OptI.cases
  · rfl
  · have he : False = True := congrArg OptI.isSome h
    exact False.elim (he.mpr trivial)
  · have he : True = False := congrArg OptI.isSome h
    exact False.elim (he.mp trivial)
  · exact some_inj.mpr (RootI.map_injective hf (some_inj.mp h))

end OptI

end Conjectures.Bsd.SeedEcTower

end

end


/- Adapted from EC/Width/KbI.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower

@[simp] theorem complexRootI_val : complexRootI.val = Complex.I := rfl

namespace RootI

variable {A B : Type*} [CommRing A] [CommRing B]

variable {K : Type*} [Field K]

theorem isIntegral (i : RootI A) : IsIntegral ℤ i.val :=
  IsIntegral.of_pow (by decide : 0 < 4) ((i.pow_four).symm ▸ isIntegral_one)

end RootI

@[simp] theorem kbRootI_map : kbRootI.map (kbEmbed) = complexRootI :=
  Classical.choose_spec (RootI.map_surjective (kbEmbed) complexRootI)

@[simp] theorem kbRootI_val_map : kbEmbed kbRootI.val = Complex.I :=
  congrArg RootI.val kbRootI_map

@[simp] theorem kbI_isSome : kbI.isSome := trivial

variable {K : Type*} [Field K]

namespace RootI

variable (i : RootI K) (R : ValuationSubring K)

@[simp] theorem valRestrict_map : (i.valRestrict R).map R.subtype = i := rfl

@[simp] theorem map_valRestrict (j : RootI R) : (j.map R.subtype).valRestrict R = j := rfl

end RootI

namespace OptI

variable (I : OptI K) (R : ValuationSubring K)

@[simp] theorem valRestrict_isSome : (I.valRestrict R).isSome ↔ I.isSome := Iff.rfl

@[simp] theorem valRestrict_get (h : I.isSome) :
    (I.valRestrict R).get h = (I.get h).valRestrict R := rfl

@[simp] theorem valRestrict_map : (I.valRestrict R).map R.subtype = I := rfl

@[simp] theorem map_valRestrict (J : OptI R) : (J.map R.subtype).valRestrict R = J := rfl

end OptI

end Conjectures.Bsd.SeedEcTower

end

end

end


/- Adapted from EC/Width/Rotation.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open AG AG.Space CategoryTheory

variable {E : Curve} {A B : Type} [CommRing A] [CommRing B]

namespace Rot

variable (u v : Rot E A)

@[simp] theorem one_map (f : A →+* B) : (1 : Rot E A).map f = 1 := by apply Rot.ext; simp

@[simp] theorem mul_map (f : A →+* B) : (u * v).map f = u.map f * v.map f := by apply Rot.ext; simp

@[simp] theorem gauss_map (i : RootI A) (f : A →+* B) :
    (gauss i).map f = gauss (i.map f) := rfl

theorem raw_raw (p : Raw A) : v.raw (u.raw p) = (u * v).raw p :=
  Raw.ext rfl rfl (mul_assoc ..)

variable (P : E.Proj A)

open scoped Classical in

open scoped Classical in

@[simp] theorem proj_affine (x y : A) (h : E.On x y) :
    u.proj (Proj.affine x y h) = Proj.affine _ _ (u.on h) := by
  rw [proj, dite_eq_left (by simp)]; rfl

@[simp] theorem factor_affine (x y : A) (h : E.On x y) :
    u.factor (Proj.affine x y h) = u.val := by simp [factor]

@[simp] theorem factor_zero [IsLocalRing A] : u.factor 0 = 1 := by simp [factor]

@[simp] theorem neg_one_proj : (-1 : Rot E A).proj P = -P := by
  unfold proj
  split <;> apply Proj.toRaw_injective
  · next h =>
    rw [P.toRaw_neg_of_isUnit h]
    apply Raw.ext <;> simp [P.z_eq_one h]
  · next h =>
    rw [P.toRaw_neg_of_nonunit h]
    apply Raw.ext <;> simp

@[simp] theorem one_proj : (1 : Rot E A).proj P = P := by
  unfold proj
  split
  · next h => apply Proj.ext <;> simp [P.z_eq_one h]
  · apply Proj.ext <;> simp

theorem proj_proj : v.proj (u.proj P) = (u * v).proj P := by
  refine (Proj.scale_unique (((v.factor_isUnit (u.proj P)).mul (u.factor_isUnit P)))
    ((u * v).factor_isUnit P) ?_).1
  rw [← Raw.scale_scale, ← spec, ← raw_scale, ← spec, raw_raw, spec]

abbrev overLR (R : LR A) : Rot E R := u.map (algebraMap A R)

@[simp] theorem hom_apply {R} (x : E.X A R) : u.hom x = (u.overLR R).proj x := rfl

theorem base_hom (f : A →+* B) : u.hom.base f = (u.map f).hom := rfl

theorem mul_hom : (u * v).hom = u.hom ≫ v.hom := by
  apply Hom.ext
  intro R x
  rw [Space.comp_apply, hom_apply, hom_apply, hom_apply, proj_proj]
  simp only [overLR, mul_map]

@[simp] theorem one_hom : (1 : Rot E A).hom = 𝟙 (E.X A) := by
  apply Hom.ext
  intro R x
  rw [hom_apply, overLR, one_map, one_proj, Space.id_apply]

theorem neg_one_hom_apply {R} (x : E.X A R) :
    (-1 : Rot E A).hom x = -x := by
  rw [hom_apply, overLR, neg_map, one_map, neg_one_proj]

theorem rigid_mult :
    (E.theta A - (E.theta A).pull u.hom).Rigid (E.origin A) u.mult := by
  refine ⟨?_, (Fn.isUnit_iff _).mpr fun x => factor_isUnit _ x,
    Fn.ext _ _ fun _ => factor_zero _⟩
  intro S t
  let a := Proj.gridFactor t.grid t.x
  let b := Proj.gridFactor t.grid (fun i => u.hom (t.x i))
  have h : t.tgt u.mult * a = b * t.src u.mult := (u.grid t.grid t.x).2
  rw [Line.sub_act]
  change _ = ((a⁻¹ / b⁻¹ : Sˣ) : S) * _
  rw [div_eq_mul_inv, inv_inv, Units.val_mul, mul_assoc, ← h, mul_left_comm,
      Units.inv_mul, mul_one]

theorem pic_theta : u.hom.pic (E.theta A).pic = (E.theta A).pic :=
  (Line.ready_sub.mp u.rigid_mult.ready).2

theorem mult_sz : u.mult * u.hom.comap (E.sz A) = u.val • E.sz A := by
  apply Fn.ext
  intro R x
  rw [Fn.mul_apply, Hom.comap_apply, hom_apply, sz_apply, mul_comm,
      Fn.smul_apply, sz_apply, Algebra.smul_def, mul_comm _ x.z]
  exact (congrArg Raw.z ((u.overLR R).spec x)).symm

theorem mult_sx : u.mult ^ 2 * u.hom.comap (E.sx A) = E.sx A := by
  apply Fn.ext
  intro R x
  rw [Fn.mul_apply, Fn.pow_apply, mul_comm]
  exact (congrArg Raw.x ((u.overLR R).spec x)).symm

theorem mult_sy : u.mult ^ 3 * u.hom.comap (E.sy A) = E.sy A := by
  apply Fn.ext
  intro R x
  rw [Fn.mul_apply, Fn.pow_apply, mul_comm]
  exact (congrArg Raw.y ((u.overLR R).spec x)).symm

end Rot

end Conjectures.Bsd.SeedEcTower.Curve

namespace Conjectures.Bsd.SeedEcTower.RootI

open Curve AG AG.Space CategoryTheory

variable {A B : Type} [CommRing A] [CommRing B] (i : RootI A)

@[simp] theorem proj_affine (x y : A) (h : aux.On x y) :
    i.proj (Proj.affine x y h) = Proj.affine _ _ (i.on h) := by
  rw [proj, Rot.proj_affine]
  apply Proj.ext <;> simp [i.sq, mul_comm]

variable (P : aux.Proj A)

@[simp] theorem proj_proj : i.proj (i.proj P) = -P := by
  unfold proj
  have e : Rot.gauss i * Rot.gauss i = -1 := Rot.ext i.mul_self
  rw [Rot.proj_proj, e, Rot.neg_one_proj]

@[simp] theorem neg_proj : (-i).proj P = -(i.proj P) := by
  unfold proj
  have e : Rot.gauss (-i) = Rot.gauss i * -1 := by apply Rot.ext; simp
  rw [e, ← Rot.proj_proj, Rot.neg_one_proj]

@[simp] theorem proj_neg : i.proj (-P) = -(i.proj P) := by
  rw [← i.proj_proj P, i.proj_proj]

@[simp] theorem hom_apply {R} (x : aux.X A R) :
    i.hom x = (i.map (algebraMap A R)).proj x := rfl

theorem base_hom (f : A →+* B) : i.hom.base f = (i.map f).hom := rfl

theorem pic_theta : i.hom.pic (aux.theta A).pic = (aux.theta A).pic :=
  (Rot.gauss i).pic_theta

end Conjectures.Bsd.SeedEcTower.RootI

end

end

end


/- Adapted from EC/Width/PowX.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.Curve

open CategoryTheory AG AG.Space

variable (E : Curve) (A : Type) [CommRing A] {B : Type} [CommRing B]

variable {ι κ : Type} (c : ι → Color)

@[simp] theorem axis_apply (i : ι) {R} (x : E.powX A c R) :
    E.axis A c i x = x i := rfl

@[simp] theorem axes_apply (f : κ → ι) {R} (x : E.powX A c R) (j : κ) :
    E.axes A c f x j = x (f j) := rfl

theorem axes_axis (f : κ → ι) (j : κ) :
    E.axes A c f ≫ E.axis A (c ∘ f) j = E.axis A c (f j) := rfl

theorem axes_axisLine (f : κ → ι) (j : κ) :
    (E.axisLine A (c ∘ f) j).pull (E.axes A c f) = E.axisLine A c (f j) := rfl

theorem axes_id : E.axes A c id = 𝟙 (E.powX A c) := rfl

theorem axes_comp {μ : Type} (f : κ → ι) (g : μ → κ) :
    E.axes A c f ≫ E.axes A (c ∘ f) g = E.axes A c (f ∘ g) := rfl

variable {A}

theorem base_powX (φ : A →+* B) : (E.powX A c).base φ = E.powX B c := rfl

theorem base_axis (φ : A →+* B) (i : ι) :
    (E.axis A c i).base φ = E.axis B c i := rfl

theorem base_axisLine (φ : A →+* B) (i : ι) :
    (E.axisLine A c i).base φ = E.axisLine B c i := rfl

theorem base_axes (φ : A →+* B) (f : κ → ι) :
    (E.axes A c f).base φ = E.axes B c f := rfl

variable {E c}

theorem axes_ext {Y : Space A} {f g : Y ⟶ E.powX A c}
    (h : ∀ i, f ≫ E.axis A c i = g ≫ E.axis A c i) : f = g :=
  Hom.ext _ _ fun x => funext fun i => congrArg (fun v => Hom.app v x) (h i)

end Conjectures.Bsd.SeedEcTower.Curve

end

end

end
