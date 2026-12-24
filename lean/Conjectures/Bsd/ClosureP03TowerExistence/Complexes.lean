import Mathlib
import Conjectures.Bsd.ClosureP03TowerExistence.Cohomology

/- Port of OpenAI math, RADCOM, Apache-2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   Adapted for the verified SeedEcTower declarations and version 4.36.0.
-/
noncomputable section


/- Adapted from EC/H/IsBC.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Function TensorProduct

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

variable {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N]
  [AddCommGroup P] [Module C P]

variable {φ : A →+* B} {ψ : B →+* C} {χ : A →+* C}

structure IsBC (f : M →ₛₗ[φ] N) : Prop where
  model : ∀ [Algebra A B], algebraMap A B = φ →
    ∃ e : B ⊗[A] M ≃ₗ[B] N, ∀ x, e (1 ⊗ₜ x) = f x

namespace IsBC

section

variable [Algebra A B]

def tensor (A B M : Type*) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup M] [Module A M] :
    M →ₛₗ[algebraMap A B] B ⊗[A] M where
  toFun x := 1 ⊗ₜ x
  map_add' _ _ := tmul_add ..
  map_smul' _ _ := by rw [tmul_smul, algebraMap_smul]

@[simp] lemma tensor_apply (x : M) : tensor A B M x = 1 ⊗ₜ x := rfl

lemma linearize_exists (f : M →ₛₗ[algebraMap A B] N) :
    ∃ g : B ⊗[A] M →ₗ[B] N, ∀ b x, g (b ⊗ₜ x) = b • f x := by
  let := Module.compHom N (algebraMap A B)
  let : IsScalarTower A B N :=
    ⟨fun a b n => (congrArg (· • n) (Algebra.smul_def a b)).trans (mul_smul _ _ _)⟩
  let l : M →ₗ[A] N := { f with map_smul' := f.map_smul' }
  exact ⟨AlgebraTensorModule.lift (LinearMap.toSpanSingleton B _ l),
    fun _ _ => AlgebraTensorModule.lift_tmul ..⟩

def linearize (f : M →ₛₗ[algebraMap A B] N) : B ⊗[A] M →ₗ[B] N :=
  (linearize_exists f).choose

@[simp] lemma linearize_tmul (f : M →ₛₗ[algebraMap A B] N) (b : B) (x : M) :
    linearize f (b ⊗ₜ x) = b • f x :=
  (linearize_exists f).choose_spec _ _

variable {f : M →ₛₗ[algebraMap A B] N}

lemma of_equiv (e : B ⊗[A] M ≃ₗ[B] N)
    (h : ∀ x, e (1 ⊗ₜ x) = f x) : IsBC f := by
  rename_i alg
  constructor
  intro alg' hh
  obtain rfl : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun hh)
  exact ⟨e,h⟩

lemma tensor_isBC : IsBC (tensor A B M) :=
  of_equiv (LinearEquiv.refl _ _) (fun _ => rfl)

lemma iff_linearize : IsBC f ↔ Bijective (linearize f) := by
  constructor
  · intro h
    obtain ⟨e,he⟩ := h.model rfl
    have : linearize f = e.toLinearMap := by
      apply LinearMap.ext
      intro z
      induction z using TensorProduct.inductionWithZero with
      | zero => simp
      | add _ _ hx hy => rw [map_add,map_add,hx,hy]
      | tmul b x =>
        rw [linearize_tmul, ← he, ← map_smul, smul_tmul', smul_eq_mul, mul_one]
        rfl
    exact this ▸ e.bijective
  · intro h
    apply of_equiv (LinearEquiv.ofBijective _ h)
    intro x
    exact (linearize_tmul _ _ _).trans (one_smul _ _)

def equiv (h : IsBC f) : B ⊗[A] M ≃ₗ[B] N :=
  LinearEquiv.ofBijective _ (iff_linearize.mp h)

@[simp] lemma equiv_tmul (h : IsBC f) (b : B) (x : M) :
    h.equiv (b ⊗ₜ x) = b • f x := linearize_tmul ..

end

variable {f : M →ₛₗ[φ] N}

lemma induction (h : IsBC f) {P : N → Prop} (y : N)
    (gen : ∀ b : B, ∀ x, P (b • f x))
    (add : ∀ u v, P u → P v → P (u + v)) : P y := by
  let := φ.toAlgebra
  obtain ⟨x,rfl⟩ := h.equiv.surjective y
  induction x using TensorProduct.inductionWithZero with
  | zero => simpa using gen 0 0
  | tmul => rw [equiv_tmul]; apply gen
  | add _ _ hx hy => rw [map_add]; exact add _ _ hx hy

lemma ext (h : IsBC f) {g k : N →ₛₗ[ψ] P} (he : ∀ x, g (f x) = k (f x)) : g = k :=
  LinearMap.ext fun y => h.induction (P := fun t => g t = k t) y
    (fun _ _ => by rw [map_smulₛₗ, map_smulₛₗ, he])
    (fun _ _ e e' => by rw [map_add,map_add,e,e'])

section

variable {Q : Type*} [AddCommGroup Q] [Module B Q]

def lift (h : IsBC f) (g : M →ₛₗ[φ] Q) : N →ₗ[B] Q :=
  let := φ.toAlgebra
  (linearize g).comp h.equiv.symm.toLinearMap

@[simp] lemma lift_apply (h : IsBC f) (g : M →ₛₗ[φ] Q) (x : M) :
    h.lift g (f x) = g x := by
  let := φ.toAlgebra
  change linearize g (h.equiv.symm (f x)) = g x
  rw [show f x = h.equiv (1 ⊗ₜ x) by simp, LinearEquiv.symm_apply_apply,
    linearize_tmul, one_smul]

lemma iff_bijective (h : IsBC f) {g : M →ₛₗ[φ] Q} (k : N →ₗ[B] Q)
    (he : ∀ x, k (f x) = g x) : IsBC g ↔ Bijective k := by
  let := φ.toAlgebra
  have : linearize g = k.comp h.equiv.toLinearMap := by
    apply tensor_isBC.ext
    intro x
    simp [he]
  rw [iff_linearize, this]
  exact h.equiv.bijective.of_comp_iff _

end

section

lemma exists_lift (h : IsBC f) (ψ : B →+* C) (hψ : ψ.comp φ = χ)
    (g : M →ₛₗ[χ] P) :
    ∃ k : N →ₛₗ[ψ] P, ∀ x, k (f x) = g x := by
  subst χ
  let := Module.compHom P ψ
  let g' : M →ₛₗ[φ] P := { g with map_smul' := g.map_smul' }
  exact ⟨{ h.lift g' with map_smul' := (h.lift g').map_smul' }, h.lift_apply g'⟩

variable [RingHomCompTriple φ ψ χ]

lemma comp {g : N →ₛₗ[ψ] P} (hg : IsBC g) (h : IsBC f) :
    IsBC (g.comp f : M →ₛₗ[χ] P) := by
  let := χ.toAlgebra
  let t : M →ₛₗ[χ] C ⊗[A] M := tensor A C M
  obtain ⟨k,hk⟩ := h.exists_lift ψ RingHomCompTriple.comp_eq t
  let l := linearize (g.comp f : M →ₛₗ[χ] P)
  have hl (x) : l (t x) = g (f x) :=
    (linearize_tmul _ _ _).trans (one_smul _ _)
  have e₁ : l.comp (hg.lift k) = LinearMap.id := by
    apply hg.ext
    have e : l.comp k = g := h.ext (fun x => by rw [LinearMap.comp_apply,hk,hl])
    intro y
    rw [LinearMap.comp_apply,lift_apply]
    exact DFunLike.congr_fun e y

  have e₂ : (hg.lift k).comp l = LinearMap.id := by
    have ht : IsBC t := tensor_isBC
    apply ht.ext
    intro x
    rw [LinearMap.comp_apply,hl,lift_apply,hk,LinearMap.id_apply]
  apply iff_linearize.mpr
  change Bijective l
  exact ⟨(show LeftInverse (hg.lift k) l from DFunLike.congr_fun e₂).injective,
    (show RightInverse (hg.lift k) l from DFunLike.congr_fun e₁).surjective⟩

lemma comp_iff (g : N →ₛₗ[ψ] P) (h : IsBC f) :
    IsBC (g.comp f : M →ₛₗ[χ] P) ↔ IsBC g := by
  refine ⟨fun hgf => ?_, fun hg => hg.comp h⟩
  let := ψ.toAlgebra
  let k : N →ₛₗ[ψ] C ⊗[B] N := tensor B C N
  have hk : IsBC k := tensor_isBC
  apply iff_linearize.mpr
  exact ((hk.comp h).iff_bijective (linearize g)
    (fun x => (linearize_tmul _ _ _).trans (one_smul _ _))).mp hgf

end

lemma comp_iff_of_eq (h : IsBC f) (e : ψ.comp φ = χ)
    {g : N →ₛₗ[ψ] P} {k : M →ₛₗ[χ] P} (he : ∀ x, g (f x) = k x) :
    IsBC k ↔ IsBC g := by
  let : RingHomCompTriple φ ψ χ := ⟨e⟩
  rw [← show g.comp f = k from LinearMap.ext he]
  exact h.comp_iff g

lemma comp_of_eq (h : IsBC f) {g : N →ₛₗ[ψ] P} (hg : IsBC g) (e : ψ.comp φ = χ)
    {k : M →ₛₗ[χ] P} (he : ∀ x, g (f x) = k x) : IsBC k :=
  (h.comp_iff_of_eq e he).mpr hg

lemma id : IsBC (LinearMap.id : M →ₗ[A] M) :=
  of_equiv (TensorProduct.lid A M) (fun _ => one_smul _ _)

lemma linear_iff {Q : Type*} [AddCommGroup Q] [Module A Q] (l : M →ₗ[A] Q) :
    IsBC l ↔ Bijective l := id.iff_bijective l (fun _ => rfl)

lemma square {M' N' : Type*} [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module B N'] (h : IsBC f) {f' : M' →ₛₗ[φ] N'}
    (g : M →ₗ[A] M') (k : N →ₗ[B] N') (he : ∀ x, k (f x) = f' (g x))
    (hg : Bijective g) (hk : Bijective k) : IsBC f' :=
  (((linear_iff g).mpr hg).comp_iff f').mp ((h.iff_bijective k he).mpr hk)

end IsBC

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Cech.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG.Cech

open Function Set

universe u

variable {ι κ : Type} {m n : ℕ}

abbrev Word (ι : Type) (n : ℕ) := Fin n → ι

abbrev cons (i : ι) (v : Word ι n) : Word ι (n+1) := Fin.cons i v

lemma range_tail (w : Word ι (n+1)) : range (Fin.tail w) ⊆ range w := by
  rintro _ ⟨j,rfl⟩
  exact ⟨j.succ,rfl⟩

lemma range_cons (i : ι) (v : Word ι n) : range v ⊆ range (cons i v) := by
  rintro _ ⟨j,rfl⟩
  exact ⟨j.succ,Fin.cons_succ ..⟩

lemma range_cons_mono (i : ι) {v : Word ι m} {w : Word ι n}
    (h : range v ⊆ range w) : range (cons i v) ⊆ range (cons i w) := by
  rintro _ ⟨j,rfl⟩
  cases j using Fin.cases with
  | zero => exact ⟨0,by simp [cons]⟩
  | succ j =>
    simp only [cons,Fin.cons_succ]
    exact range_cons _ _ (h ⟨_,rfl⟩)

lemma range_comp_mono (f : ι → κ) {v : Word ι m} {w : Word ι n}
    (h : range v ⊆ range w) : range (f ∘ v) ⊆ range (f ∘ w) := by
  rw [range_comp,range_comp]; exact image_mono h

section

variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

def alt : ∀ {n : ℕ}, (Word ι n → M) → (Word ι (n+1) → M)
  | 0, c, w => c (Fin.tail w)
  | _+1, c, w => c (Fin.tail w) - alt (c ∘ cons (w 0)) (Fin.tail w)

lemma alt_cons (c : Word ι (n+1) → M) (i) (v) :
    alt c (cons i v) = c v - alt (c ∘ cons i) v := by
  rw [alt,cons,Fin.cons_zero,Fin.tail_cons]

lemma alt_congr {c c' : Word ι n → M} {w}
    (h : ∀ v, range v ⊆ range w → c v = c' v) : alt c w = alt c' w := by
  induction n with
  | zero => rw [alt,alt]; exact h _ (range_tail _)
  | succ n ih =>
    rw [alt,alt,h _ (range_tail _)]
    apply congrArg (_ - ·)
    apply ih
    intro v hv
    have := range_cons_mono (w 0) hv
    rw [show cons (w 0) (Fin.tail w) = w from Fin.cons_self_tail w] at this
    exact h _ this

lemma alt_add (c d : Word ι n → M) : alt (c+d) = alt c + alt d := by
  funext w
  induction n with
  | zero => simp only [Pi.add_apply,alt]
  | succ n ih =>
    rw [Pi.add_apply,alt,alt,alt,Pi.add_apply,
      show (c+d) ∘ cons (w 0) = (c ∘ cons (w 0)) + (d ∘ cons (w 0)) from rfl,ih]
    exact add_sub_add_comm ..

lemma alt_map (c : Word ι n → M) (f : M →+ N) :
    alt (f ∘ c) = f ∘ alt c := by
  funext w
  induction n with
  | zero => simp only [comp_apply,alt]
  | succ n ih =>
    rw [comp_apply,alt,alt,comp_assoc,ih,map_sub]
    rfl

lemma alt_sub (c d : Word ι n → M) : alt (c-d) = alt c - alt d := by
  rw [eq_sub_iff_add_eq,←alt_add,sub_add_cancel]

lemma alt_sq (c : Word ι n → M) : alt (alt c) = 0 := by
  induction n with
  | zero =>
    funext w
    simp only [alt,comp_apply,Pi.zero_apply]
    rw [sub_eq_zero]
    exact congrArg c (Subsingleton.elim ..)
  | succ n ih =>
    funext w
    rw [alt,show alt c ∘ cons (w 0) = c - alt (c ∘ cons (w 0)) from funext (alt_cons c (w 0)),
      alt_sub,ih,sub_zero,sub_self,Pi.zero_apply]

lemma alt_pull (c : Word ι n → M) (g : κ → ι) (w) :
    alt c (g ∘ w) = alt (fun v ↦ c (g ∘ v)) w := by
  induction n with
  | zero => rw [alt,alt,Fin.comp_tail]
  | succ n ih =>
    rw [alt,alt,←Fin.comp_tail,ih]
    have e : ((fun v ↦ c (g ∘ v)) ∘ cons (w 0)) =
        fun v ↦ (c ∘ cons ((g ∘ w) 0)) (g ∘ v) := by
      funext v; exact congrArg c (Fin.comp_cons ..)
    rw [e]

end

structure Coeff (R : Type) [CommRing R] (ι : Type) where
  val : ∀ {n}, Word ι n → Type u
  [add : ∀ {n} (w : Word ι n), AddCommGroup (val w)]
  [mod : ∀ {n} (w : Word ι n), Module R (val w)]
  res : ∀ {m n} {v : Word ι m} {w : Word ι n},
    range v ⊆ range w → val v →ₗ[R] val w
  res_self : ∀ {n} {w : Word ι n} (x : val w), res Subset.rfl x = x
  res_res : ∀ {l m n} {u : Word ι l} {v : Word ι m} {w : Word ι n}
    (h : range v ⊆ range w) (k : range u ⊆ range v) (x : val u),
    res h (res k x) = res (k.trans h) x

instance coeffAddition {R : Type} [CommRing R] (F : Coeff R ι) {n} (w : Word ι n) : AddCommGroup (F.val w) := F.add w
instance coeffModule {R : Type} [CommRing R] (F : Coeff R ι) {n} (w : Word ι n) : Module R (F.val w) := F.mod w
namespace Coeff

variable {R : Type} [CommRing R]

variable (F : Coeff.{u} R ι)

abbrev Term (n : ℕ) := (w : Word ι n) → F.val w

open Classical in

def atWord (w : Word ι m) : F.Term n →ₗ[R] (Word ι n → F.val w) where
  toFun c v := if h : range v ⊆ range w then F.res h (c v) else 0
  map_add' c d := by
    funext v; by_cases h : range v ⊆ range w <;> simp [h]
  map_smul' a c := by
    funext v; by_cases h : range v ⊆ range w <;> simp [h]

lemma atWord_val (c : F.Term n) {w : Word ι m} {v : Word ι n} (h : range v ⊆ range w) :
    F.atWord w c v = F.res h (c v) := by
  classical
  exact dite_eq_left h

def δ (n : ℕ) : F.Term n →ₗ[R] F.Term (n+1) where
  toFun c w := alt (F.atWord w c) w
  map_add' c d := by funext w; rw [map_add,alt_add]; rfl
  map_smul' a c := by
    funext w; rw [map_smul]
    exact congrFun (alt_map (F.atWord w c)
      (a • LinearMap.id (R:=R)).toAddMonoidHom) w

lemma δ_val (c : F.Term n) (w) :
    F.δ n c w = alt (F.atWord w c) w := rfl

lemma res_δ (c : F.Term n) {w : Word ι m} {v : Word ι (n+1)}
    (h : range v ⊆ range w) :
    F.res h (F.δ n c v) = alt (F.atWord w c) v := by
  refine (congrFun (alt_map (F.atWord v c) (F.res h).toAddMonoidHom) v).symm.trans ?_
  apply alt_congr
  intro u k
  change F.res h (F.atWord v c u) = _
  rw [F.atWord_val _ k,F.atWord_val _ (k.trans h),F.res_res]

lemma δ_sq (c : F.Term n) : F.δ _ (F.δ _ c) = 0 := by
  funext w
  rw [δ_val]
  refine Eq.trans ?_ (congrFun (alt_sq (F.atWord w c)) w)
  apply alt_congr
  intro v h
  rw [F.atWord_val _ h,F.res_δ]

def cx : Cx R where
  obj n := F.Term (n+1)
  d n := F.δ (n+1)
  dd x := F.δ_sq x

lemma δ_zero (c : F.Term 0) (w : Word ι 1) :
    F.δ _ c w = F.res (range_tail w) (c (Fin.tail w)) := by
  rw [δ_val,alt,F.atWord_val _ (range_tail w)]

abbrev fst (w : Word ι 2) : Word ι 1 := cons (w 0) (Fin.tail (Fin.tail w))

lemma range_fst (w : Word ι 2) : range (fst w) ⊆ range w := by
  rintro _ ⟨j,rfl⟩
  have hj : j = 0 := Subsingleton.elim ..
  exact ⟨0,by rw [hj,fst,cons,Fin.cons_zero]⟩

lemma δ_one (c : F.Term 1) (w : Word ι 2) :
    F.δ _ c w = F.res (range_tail w) (c (Fin.tail w)) - F.res (range_fst w) (c (fst w)) := by
  rw [δ_val,alt,alt,comp_apply,F.atWord_val _ (range_tail w),
    ←show fst w = cons _ _ from rfl,F.atWord_val _ (range_fst w)]

lemma exact_of_full (i : ι)
    (hi : ∀ {n} (w : Word ι n), Bijective (F.res (range_cons i w))) (n : ℕ) :
    Function.Exact (F.δ n) (F.δ (n+1)) := by
  intro c
  refine ⟨fun hc ↦ ?_,fun ⟨b,hb⟩ ↦ by rw [←hb,F.δ_sq]⟩
  choose b hb using fun v : Word ι n ↦ (hi v).2 (c (cons i v))
  refine ⟨b,?_⟩
  funext w
  have h := congrFun hc (cons i w)
  rw [F.δ_val,alt_cons,Pi.zero_apply,sub_eq_zero,F.atWord_val _ (range_cons i w)] at h
  apply (hi w).1
  rw [h,F.res_δ]
  apply alt_congr
  intro v k
  rw [F.atWord_val _ (k.trans (range_cons i w)),comp_apply,
    F.atWord_val _ (range_cons_mono i k),←hb v,F.res_res]

variable {S : Type} [CommRing S]

variable (G : Coeff.{u} S κ)

structure Map (φ : R →+* S) (g : κ → ι) where
  val : ∀ {n} (w : Word κ n), F.val (g ∘ w) →ₛₗ[φ] G.val w
  natural : ∀ {m n} {v : Word κ m} {w : Word κ n} (h : range v ⊆ range w) (x),
    G.res h (val v x) = val w (F.res (range_comp_mono g h) x)

namespace Map

variable {F G} {φ : R →+* S} {g : κ → ι} (f : F.Map G φ g)

def term (n : ℕ) : F.Term n →ₛₗ[φ] G.Term n where
  toFun c w := f.val w (c (g ∘ w))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ LinearMap.map_smul' _ _ _

lemma comm (c : F.Term n) :
    G.δ n (f.term n c) = f.term _ (F.δ n c) := by
  funext w
  change alt (G.atWord w (f.term n c)) w = f.val w (alt (F.atWord (g ∘ w) c) (g ∘ w))
  rw [alt_pull]
  refine (alt_congr ?_).trans (congrFun (alt_map
    (fun v ↦ F.atWord (g ∘ w) c (g ∘ v)) (f.val w).toAddMonoidHom) w)
  intro v k
  rw [G.atWord_val _ k]
  change G.res k (f.val v _) = f.val w (F.atWord _ c _)
  rw [f.natural,F.atWord_val _ (range_comp_mono g k)]

def cx : F.cx.Map φ G.cx where
  f _ := f.term _
  commute := f.comm

lemma term_surjective (hg : Injective g) (h : ∀ w : Word κ n, Surjective (f.val w)) :
    Surjective (f.term n) := by
  intro y
  have hv : ∀ v : Word ι n, ∃ x : F.val v, ∀ w : Word κ n, ∀ e : v = g ∘ w,
      f.val w (e ▸ x) = y w := by
    intro v
    by_cases he : v ∈ range (fun w ↦ g ∘ w)
    · obtain ⟨w,rfl⟩ := he
      obtain ⟨x,hx⟩ := h w (y w)
      refine ⟨x,fun w' e ↦ ?_⟩
      obtain rfl := hg.comp_left e
      exact hx
    · exact ⟨0,fun w e ↦ False.elim (he ⟨w,e.symm⟩)⟩
  choose x hx using hv
  exact ⟨x,funext fun w ↦ hx _ w rfl⟩

lemma term_injective (hg : Surjective g) (h : ∀ w : Word κ n, Injective (f.val w)) :
    Injective (f.term n) := by
  intro x y e
  funext v
  choose w hw using fun j ↦ hg (v j)
  obtain rfl : g ∘ w = v := funext hw
  exact h w (congrFun e w)

lemma term_bijective (hg : Bijective g) (h : ∀ w : Word κ n, Bijective (f.val w)) :
    Bijective (f.term n) :=
  ⟨f.term_injective hg.2 (fun w ↦ (h w).1), f.term_surjective hg.1 (fun w ↦ (h w).2)⟩

end Map

abbrev Hom (F : Coeff.{u} R ι) (G : Coeff.{u} R κ) (g : κ → ι) :=
  F.Map G (RingHom.id R) g

lemma ses {A B C : Coeff.{u} R ι} (i : A.Hom B id) (p : B.Hom C id)
    (h : ∀ n (w : Word ι (n+1)), Injective (i.val w) ∧ Function.Exact (i.val w) (p.val w) ∧
        Surjective (p.val w)) :
    Cx.SES i.cx p.cx where
  inj n := i.term_injective surjective_id (fun w ↦ (h n w).1)
  surj n := p.term_surjective injective_id (fun w ↦ (h n w).2.2)
  ex n b := by
    constructor
    · intro hb
      have hb' (w : Word ι (n+1)) : p.val w (b w) = 0 := congrFun hb w
      choose a ha using fun w ↦ ((h n w).2.1 (b w)).mp (hb' w)
      exact ⟨a,funext ha⟩
    · rintro ⟨a,rfl⟩
      exact funext fun w ↦ ((h n w).2.1 _).mpr ⟨a w,rfl⟩

lemma mv {A C : Coeff.{u} R ι} {B D : Coeff.{u} R κ} {e : κ → ι}
    (f : A.Hom B e) (g : A.Hom C id) (h : B.Hom D id) (k : C.Hom D e) (he : Injective e)
    (sq : ∀ n (w : Word κ (n+1)) x, h.val w (f.val w x) = k.val w (g.val (e ∘ w) x))
    (hf : ∀ n (w : Word κ (n+1)), Bijective (f.val w))
    (hk : ∀ n (w : Word κ (n+1)), Bijective (k.val w))
    (hg : ∀ n (v : Word ι (n+1)), v ∉ range (fun w ↦ e ∘ w) → Bijective (g.val v)) :
    Cx.MV f.cx g.cx h.cx k.cx where
  comm {n} a := funext fun w ↦ sq n w _
  surj n := k.term_surjective he fun w ↦ (hk n w).2
  uniq {n} {a a'} h₁ h₂ := by
    funext v
    by_cases hv : v ∈ range (fun w ↦ e ∘ w)
    · obtain ⟨w,rfl⟩ := hv
      exact (hf n w).1 (congrFun h₁ w)
    · exact (hg n v hv).1 (congrFun h₂ v)
  glue {n} b c hbc := by
    obtain ⟨a,rfl⟩ := f.term_surjective he (fun w ↦ (hf n w).2) b
    have hv (v : Word ι (n+1)) : ∃ x, g.val v x = c v ∧ (v ∈ range (fun w ↦ e ∘ w) → x = a v) := by
      by_cases h : v ∈ range (fun w ↦ e ∘ w)
      · obtain ⟨w,rfl⟩ := h
        exact ⟨_, (hk n w).1 ((sq n w _).symm.trans (congrFun hbc w)), fun _ ↦ rfl⟩
      · obtain ⟨x,hx⟩ := (hg n v h).2 (c v)
        exact ⟨x,hx,fun h' ↦ False.elim (h h')⟩
    choose x hx hx' using hv
    exact ⟨x,funext (fun w ↦ congrArg (f.val w) (hx' _ ⟨w,rfl⟩)),funext hx⟩

end Coeff

end Conjectures.Bsd.SeedEcTower.AG.Cech

end

end

end


/- Adapted from EC/H/LES.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Function

universe u

variable {R : Type} [CommRing R]

section

variable {A B C A' B' C' : ℕ → Type*}

variable [∀ n, AddCommGroup (A n)] [∀ n, Module R (A n)]

variable [∀ n, AddCommGroup (B n)] [∀ n, Module R (B n)]

variable [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)]

variable [∀ n, AddCommGroup (A' n)] [∀ n, Module R (A' n)]

variable [∀ n, AddCommGroup (B' n)] [∀ n, Module R (B' n)]

variable [∀ n, AddCommGroup (C' n)] [∀ n, Module R (C' n)]

structure LES (i : ∀ n, A n →ₗ[R] B n) (p : ∀ n, B n →ₗ[R] C n)
    (δ : ∀ n, C n →ₗ[R] A (n+1)) : Prop where
  inj_zero : Injective (i 0)
  exact_b n : Exact (i n) (p n)
  exact_c n : Exact (p n) (δ n)
  exact_a n : Exact (δ n) (i (n+1))

variable {i : ∀ n, A n →ₗ[R] B n} {p : ∀ n, B n →ₗ[R] C n} {δ : ∀ n, C n →ₗ[R] A (n+1)}

variable {i' : ∀ n, A' n →ₗ[R] B' n} {p' : ∀ n, B' n →ₗ[R] C' n}

variable {δ' : ∀ n, C' n →ₗ[R] A' (n+1)}

lemma exact_transport {M N P M' N' P' : Type*} [Zero P] [Zero P']
    {f : M → N} {g : N → P} {f' : M' → N'} {g' : N' → P'} (h : Exact f g)
    {a : M → M'} {b : N → N'} {c : P → P'}
    (ha : Surjective a) (hb : Surjective b) (hc : Injective c)
    (hf : ∀ x, f' (a x) = b (f x)) (hg : ∀ y, g' (b y) = c (g y))
    (hz : c 0 = 0) : Exact f' g' := by
  intro y'
  constructor
  · obtain ⟨y,rfl⟩ := hb y'
    rw [hg, ← hz, hc.eq_iff, h]
    rintro ⟨x,rfl⟩
    exact ⟨_,hf x⟩
  · rintro ⟨x',rfl⟩
    obtain ⟨x,rfl⟩ := ha x'
    rw [hf,hg,(h _).mpr ⟨x,rfl⟩,hz]

lemma inj_transport {M N M' N' : Type*} {f : M → N} {f' : M' → N'} (h : Injective f)
    {a : M → M'} {b : N → N'} (ha : Surjective a) (hb : Injective b)
    (hf : ∀ x, f' (a x) = b (f x)) : Injective f' := by
  intro x' y' he
  obtain ⟨x,rfl⟩ := ha x'
  obtain ⟨y,rfl⟩ := ha y'
  rw [hf,hf] at he
  exact congrArg a (h (hb he))

lemma LES.transport (h : LES i p δ)
    (a : ∀ n, A n →ₗ[R] A' n) (b : ∀ n, B n →ₗ[R] B' n) (c : ∀ n, C n →ₗ[R] C' n)
    (ha : ∀ n, Bijective (a n)) (hb : ∀ n, Bijective (b n)) (hc : ∀ n, Bijective (c n))
    (hi : ∀ n x, i' n (a n x) = b n (i n x))
    (hp : ∀ n x, p' n (b n x) = c n (p n x))
    (hd : ∀ n x, δ' n (c n x) = a (n+1) (δ n x)) :
    LES i' p' δ' where
  inj_zero := inj_transport h.inj_zero (ha _).2 (hb _).1 (hi _)
  exact_b n := exact_transport (h.exact_b n) (ha _).2 (hb _).2 (hc _).1 (hi n) (hp n) (map_zero _)
  exact_c n := exact_transport (h.exact_c n) (hb _).2 (hc _).2 (ha _).1 (hp n) (hd n) (map_zero _)
  exact_a n := exact_transport (h.exact_a n) (hc _).2 (ha _).2 (hb _).1 (hd n) (hi _) (map_zero _)

end

namespace Cx

lemma SES.les {A B C : Cx.{u} R} {i : A.Hom B} {p : B.Hom C} (e : SES i p) :
    LES i.h p.h e.delta :=
  ⟨e.inj_zero,e.exact_b,e.exact_c,e.exact_a⟩

variable {ι : Type} {A B : Cx.{u} R}

section

variable (C : ι → Cx.{u} R)

def pi : Cx.{u} R where
  obj n := ∀ i, (C i).obj n
  d n := LinearMap.pi fun i => ((C i).d n).comp (LinearMap.proj i)
  dd x := funext fun i => (C i).dd (x i)

def proj (i) : (pi C).Hom (C i) where
  f _ := LinearMap.proj i
  commute _ := rfl

variable {C} {n : ℕ}

def piMap (g : ∀ i, B.Hom (C i)) : B.Hom (pi C) where
  f n := LinearMap.pi fun i => (g i).f n
  commute x := funext fun i => (g i).commute x

def piCycle (z : ∀ i, (C i).Z n) : (pi C).Z n :=
  ⟨fun i => (z i).val,funext fun i => (z i).property⟩

variable (C)

lemma h_pi_bijective (n : ℕ) :
    Bijective (LinearMap.pi (fun i => (proj C i).h n)) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x e
    obtain ⟨z,rfl⟩ := (pi C).cl_surj n x
    have hz (i) : (C i).cl n ((proj C i).z n z) = 0 := by
      rw [←Map.h_cl]
      exact congrFun e i
    cases n with
    | zero =>
      rw [cl_zero_iff]
      exact funext fun i => ((C i).cl_zero_iff _).mp (hz i)
    | succ n =>
      rw [cl_succ_zero_iff]
      choose d hd using fun i => ((C i).cl_succ_zero_iff _).mp (hz i)
      exact ⟨d,funext hd⟩
  · intro x
    choose z hz using fun i => (C i).cl_surj n (x i)
    exact ⟨(pi C).cl n (piCycle z),funext fun i =>
      ((proj C i).h_cl _).trans (hz i)⟩

lemma proj_piMap (g : ∀ i, B.Hom (C i)) (i) (x : B.H n) :
    (proj C i).h n ((piMap g).h n x) = (g i).h n x := by
  obtain ⟨z,rfl⟩ := B.cl_surj n x
  rw [Map.h_cl,Map.h_cl,Map.h_cl]
  rfl

end

variable {C : ι → Cx.{u} R} {f : A.Hom B} {g : ∀ i, B.Hom (C i)}

variable {M N : ℕ → Type*} {P : ι → ℕ → Type*}

variable [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)]

variable [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

variable [∀ i n, AddCommGroup (P i n)] [∀ i n, Module R (P i n)]

lemma SES.pi_les (e : SES f (piMap g))
    (v : ∀ n, M n →ₗ[R] N n)
    (w : ∀ n, N n →ₗ[R] (∀ i, P i n))
    (a : ∀ n, A.H n →ₗ[R] M n)
    (b : ∀ n, B.H n →ₗ[R] N n)
    (c : ∀ i n, (C i).H n →ₗ[R] P i n)
    (ha : ∀ n, Bijective (a n))
    (hb : ∀ n, Bijective (b n))
    (hc : ∀ i n, Bijective (c i n))
    (hf : ∀ n x, v n (a n x) = b n (f.h n x))
    (hg : ∀ i n y, w n (b n y) i = c i n ((g i).h n y))
    (ca : ∀ n, A.Z n → M n) (cc : ∀ i n, (C i).Z n → P i n)
    (hca : ∀ n z, a n (A.cl n z) = ca n z)
    (hcc : ∀ i n z, c i n ((C i).cl n z) = cc i n z) :
    ∃ δ, LES v w δ ∧ ∀ n (x : ∀ i, P i n) y, (
      ∃ (r : A.Z (n+1)) (d : B.obj n) (z : ∀ i, (C i).Z n),
        (∀ i, (g i).f n d = (z i).val) ∧
        f.f (n+1) r.val = B.d n d ∧
        (∀ i, cc i n (z i) = x i) ∧
        ca (n+1) r = y
    ) ↔ δ n x = y := by
  let k n : (pi C).H n →ₗ[R] (∀ i, P i n) :=
    LinearMap.pi fun i => (c i n).comp ((proj C i).h n)
  have hk (n) : Bijective (k n) :=
    (Equiv.piCongrRight (fun i => Equiv.ofBijective _ (hc i n))).bijective.comp (h_pi_bijective C n)
  let δ n := (a (n+1)).comp ((e.delta n).comp (LinearEquiv.ofBijective _ (hk n)).symm.toLinearMap)
  have hd (n x) : δ n (k n x) = a (n+1) (e.delta n x) :=
    congrArg (a _ ∘ e.delta n) ((LinearEquiv.ofBijective _ (hk n)).symm_apply_apply x)
  have hcl (n z i) : k n ((pi C).cl n z) i = cc i n ((proj C i).z n z) := by
    change c i n ((proj C i).h n _) = _
    rw [Map.h_cl,hcc]
  refine ⟨δ,e.les.transport a b k ha hb hk hf ?_ hd,?_⟩
  · intro n x
    funext i
    rw [hg, ← proj_piMap]
    rfl
  · intro n x y
    constructor
    · rintro ⟨r,d,z,h1,h2,h3,rfl⟩
      have hx : k n ((pi C).cl n (piCycle z)) = x :=
        funext fun i => (hcl ..).trans (h3 i)
      rw [←hx,hd,e.delta_cl (piCycle z) d r (funext h1) h2,hca]
    · rintro rfl
      obtain ⟨x',rfl⟩ := (hk n).2 x
      obtain ⟨z,rfl⟩ := (pi C).cl_surj n x'
      obtain ⟨d,r,h1,h2⟩ := e.exStepZ z
      rw [hd,e.delta_cl _ d r h1 h2,hca]
      exact ⟨r,d,fun i => (proj C i).z n z,fun i => congrFun h1 i,
        h2,fun _ => (hcl ..).symm,rfl⟩

end Cx

end Conjectures.Bsd.SeedEcTower.AG

end

end

end


/- Adapted from EC/H/Tensor.lean -/

section

section

noncomputable section

namespace Conjectures.Bsd.SeedEcTower.AG

open Function TensorProduct

section

variable (R : Type*) [CommRing R] {M U V : Type*}
  [AddCommGroup M] [Module R M]
  [AddCommGroup U] [Module R U] [AddCommGroup V] [Module R V]

variable {U' V' : Type*} [AddCommGroup U'] [AddCommGroup V']

def Paired (u : M → U → U') : Prop :=
  ∃ e : M ⊗[R] U ≃+ U', ∀ x y, e (x ⊗ₜ y) = u x y

namespace Paired

variable {R} {u : M → U → U'} {v : M → V → V'}

lemma flip (h : Paired R u) : Paired R (fun y x => u x y) := by
  obtain ⟨e,he⟩ := h
  exact ⟨(TensorProduct.comm R U M).toAddEquiv.trans e, fun _ _ => he _ _⟩

lemma right (h : Paired R u) (f : U →ₗ[R] V) (f' : U' →+ V')
    (comm : ∀ x y, f' (u x y) = v x (f y))
    (hf : Bijective f) (hf' : Bijective f') : Paired R v := by
  obtain ⟨e,he⟩ := h
  let l := LinearEquiv.ofBijective f hf
  refine ⟨((TensorProduct.congr (LinearEquiv.refl R M) l.symm).toAddEquiv.trans e).trans
    (AddEquiv.ofBijective f' hf'), ?_⟩
  intro x y
  change f' (e ((TensorProduct.congr (LinearEquiv.refl R M) l.symm) (x ⊗ₜ y))) = _
  rw [TensorProduct.congr_tmul, LinearEquiv.refl_apply, he]
  exact (comm _ _).trans (congrArg (v x) (l.apply_symm_apply y))

lemma iff_bijective (f : M ⊗[R] U →+ U') (k : ∀ x y, f (x ⊗ₜ y) = u x y) :
    Paired R u ↔ Bijective f := by
  refine ⟨?_,fun h => ⟨AddEquiv.ofBijective f h,k⟩⟩
  rintro ⟨e,he⟩
  have eq : ⇑f = ⇑e := by
    funext z
    induction z using TensorProduct.inductionWithZero with
    | zero => rw [map_zero,map_zero]
    | add _ _ h₁ h₂ => rw [map_add,map_add,h₁,h₂]
    | tmul => rw [k,he]
  rw [eq]
  exact e.bijective

lemma iff_isBC {S : Type*} [CommRing S] [Algebra R S] [Module S U']
    (f : U →ₛₗ[algebraMap R S] U') :
    Paired R (fun b : S => fun x => b • f x) ↔ IsBC f :=
  (iff_bijective (IsBC.linearize f).toAddMonoidHom (IsBC.linearize_tmul f)).trans
    IsBC.iff_linearize.symm

lemma pi {ι : Type*} [Finite ι] {P Q : ι → Type*} [∀ i, AddCommGroup (P i)]
    [∀ i, Module R (P i)] [∀ i, AddCommGroup (Q i)]
    {p : ∀ i, M → P i → Q i} (h : ∀ i, Paired R (p i)) :
    Paired R (fun x (y : ∀ i, P i) i => p i x (y i)) := by
  classical
  cases nonempty_fintype ι
  choose e he using h
  exact ⟨(TensorProduct.piRight R R M P).toAddEquiv.trans (AddEquiv.piCongrRight e),
    fun _ _ => funext fun i => he i _ _⟩

def equiv (h : Paired R u) : M ⊗[R] U ≃+ U' := h.choose

lemma equiv_tmul (h : Paired R u) (x y) : h.equiv (x ⊗ₜ y) = u x y := h.choose_spec _ _

lemma natural (hu : Paired R u) (hv : Paired R v) (f : U →ₗ[R] V) (f' : U' →+ V')
    (comm : ∀ x y, f' (u x y) = v x (f y)) (z) :
    f' (hu.equiv z) = hv.equiv (f.lTensor M z) := by
  induction z using TensorProduct.inductionWithZero with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul => rw [equiv_tmul,comm,LinearMap.lTensor_tmul,equiv_tmul]

variable {W W' : Type*} [AddCommGroup W] [Module R W] [AddCommGroup W']

variable {w : M → W → W'}

lemma kernel [Module.Flat R M] (hv : Paired R v) (hw : Paired R w)
    (i : U →ₗ[R] V) (f : V →ₗ[R] W) (i' : U' →+ V') (f' : V' →+ W')
    (inj : Injective i) (inj' : Injective i') (ex : Exact i f) (ex' : Exact i' f')
    (ci : ∀ x y, i' (u x y) = v x (i y)) (cf : ∀ x y, f' (v x y) = w x (f y)) :
    Paired R u := by
  have it := Module.Flat.lTensor_preserves_injective_linearMap (M := M) i inj
  have et := Module.Flat.lTensor_exact (M := M) ex
  have h (z : M ⊗[R] U) : ∃ a, i' a = hv.equiv (i.lTensor M z) :=
    (ex' _).mp (by rw [hv.natural hw _ _ cf, (et _).mpr ⟨z,rfl⟩, map_zero])
  choose a ha using h
  let g : M ⊗[R] U →+ U' :=
    { toFun := a
      map_zero' := inj' (by rw [ha,map_zero,map_zero,map_zero])
      map_add' := fun _ _ => inj' (by simp only [ha,map_add]) }
  apply (iff_bijective g (fun x y => inj' (by
    change i' (a _) = _; rw [ha, ci, LinearMap.lTensor_tmul, equiv_tmul]))).mpr
  constructor
  · intro x y e
    exact it (hv.equiv.injective ((ha x).symm.trans ((congrArg i' e).trans (ha y))))
  · intro y
    obtain ⟨z,hz⟩ := hv.equiv.surjective (i' y)
    obtain ⟨x,rfl⟩ := (et z).mp (hw.equiv.injective (by
      rw [map_zero, ← hv.natural hw _ _ cf, hz, (ex' _).mpr ⟨y,rfl⟩]))
    exact ⟨x, inj' ((ha x).trans hz)⟩

lemma cokernel (hu : Paired R u) (hv : Paired R v)
    (f : U →ₗ[R] V) (p : V →ₗ[R] W) (f' : U' →+ V') (p' : V' →+ W')
    (surj : Surjective p) (surj' : Surjective p') (ex : Exact f p) (ex' : Exact f' p')
    (cf : ∀ x y, f' (u x y) = v x (f y)) (cp : ∀ x y, p' (v x y) = w x (p y)) :
    Paired R w := by
  have st := LinearMap.lTensor_surjective M surj
  have et := lTensor_exact M ex surj
  have zero (z) : p.lTensor M z = 0 ↔ p' (hv.equiv z) = 0 := by
    rw [et,ex']
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨_,hu.natural hv _ _ cf x⟩
    · rintro ⟨y,hy⟩
      obtain ⟨x,rfl⟩ := hu.equiv.surjective y
      rw [hu.natural hv _ _ cf] at hy
      exact ⟨x,hv.equiv.injective hy⟩
  have eq (z z') : p.lTensor M z = p.lTensor M z' ↔ p' (hv.equiv z) = p' (hv.equiv z') := by
    simpa only [map_sub, sub_eq_zero] using zero (z-z')
  have st' := st
  choose k hk using st'
  let a x := p' (hv.equiv (k x))
  have ha (z) : a (p.lTensor M z) = p' (hv.equiv z) := (eq _ _).mp (hk _)
  let g : M ⊗[R] W →+ W' :=
    { toFun := a
      map_zero' := (zero _).mp (hk 0)
      map_add' := by
        intro x y
        obtain ⟨z,rfl⟩ := st x
        obtain ⟨z',rfl⟩ := st y
        rw [← map_add,ha,ha,ha,map_add,map_add] }
  refine (iff_bijective g ?_).mpr ⟨?_,?_⟩
  · intro x y
    obtain ⟨z,rfl⟩ := surj y
    change a (x ⊗ₜ p z) = _
    rw [← cp, ← LinearMap.lTensor_tmul, ha, equiv_tmul]
  · intro x y e
    exact (hk x).symm.trans (((eq _ _).mpr e).trans (hk y))
  · intro y
    obtain ⟨z,rfl⟩ := (surj'.comp hv.equiv.surjective) y
    exact ⟨_,ha z⟩

lemma retract (hu : Paired R u)
    (i : V →ₗ[R] U) (i' : V' →+ U') (r : U →ₗ[R] V) (r' : U' →+ V')
    (ri : LeftInverse r i) (ri' : LeftInverse r' i')
    (ci : ∀ x y, i' (v x y) = u x (i y)) (cr : ∀ x y, r' (u x y) = v x (r y)) :
    Paired R v := by
  let a : M ⊗[R] V →+ V' :=
    r'.comp (hu.equiv.toAddMonoidHom.comp (i.lTensor M).toAddMonoidHom)
  have tmul (x y) : a (x ⊗ₜ y) = v x y := by
    change r' (hu.equiv (i.lTensor M (x ⊗ₜ y))) = _
    rw [LinearMap.lTensor_tmul, equiv_tmul, cr, ri]
  refine (iff_bijective _ tmul).mpr ⟨?_,?_⟩
  · have h (z) : i' (a z) = hu.equiv (i.lTensor M z) := by
      induction z using TensorProduct.inductionWithZero with
      | zero => simp
      | add _ _ h k => simp only [map_add,h,k]
      | tmul => rw [tmul,ci,LinearMap.lTensor_tmul,equiv_tmul]
    have k : LeftInverse (r.lTensor M) (i.lTensor M) := by
      intro z
      induction z using TensorProduct.inductionWithZero with
      | zero => simp
      | add _ _ e d => simp only [map_add,e,d]
      | tmul => rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,ri]
    intro x y e
    exact k.injective (hu.equiv.injective (by rw [← h, ← h, e]))
  · have h (z) : a (r.lTensor M z) = r' (hu.equiv z) := by
      induction z using TensorProduct.inductionWithZero with
      | zero => simp
      | add _ _ h k => simp only [map_add,h,k]
      | tmul => rw [LinearMap.lTensor_tmul,tmul,equiv_tmul,cr]
    intro y
    obtain ⟨z,rfl⟩ := (ri'.surjective.comp hu.equiv.surjective) y
    exact ⟨_,h z⟩

end Paired

end

universe u

namespace Cx

variable {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S}

variable {M : Type*} [AddCommGroup M] [Module R M]

variable {A : Cx.{u} R} {B : Cx.{u} S}

private lemma exact_Z (A : Cx.{u} R) (n : ℕ) :
    Exact (A.Z n).subtype (A.d n) :=
  fun x => ⟨fun h => ⟨⟨x,h⟩,rfl⟩, by rintro ⟨y,rfl⟩; exact y.2⟩

private def diffZ (A : Cx.{u} R) (n : ℕ) : A.obj n →ₗ[R] A.Z (n+1) :=
  (A.d n).codRestrict _ (fun x => A.dd x)

private lemma exact_cl (A : Cx.{u} R) (n : ℕ) :
    Exact (diffZ A n) (A.cl (n+1)) := by
  intro x
  rw [cl_succ_zero_iff]
  exact ⟨fun ⟨y,h⟩ => ⟨y,Subtype.ext h⟩, by rintro ⟨y,rfl⟩; exact ⟨y,rfl⟩⟩

lemma paired_h [Module.Flat R M] (a : M → A.Map φ B)
    (paired : ∀ n, Paired R (fun x y => (a x).f n y)) (n : ℕ) :
    Paired R (fun x y => (a x).h n y) := by
  have hz (n) : Paired R (fun x y => (a x).z n y) :=
    (paired n).kernel (paired (n+1)) (A.Z n).subtype (A.d n)
      (B.Z n).subtype.toAddMonoidHom (B.d n).toAddMonoidHom
      Subtype.val_injective Subtype.val_injective (exact_Z A n) (exact_Z B n)
      (fun _ _ => rfl) (fun x y => (a x).commute y)
  cases n with
  | zero =>
    exact (hz 0).right (A.cl 0) (B.cl 0).toAddMonoidHom
      (fun x y => ((a x).h_cl y).symm)
      ⟨A.cl_zero_inj,A.cl_surj 0⟩ ⟨B.cl_zero_inj,B.cl_surj 0⟩
  | succ n =>
    exact (paired n).cokernel (hz (n+1)) (diffZ A n) (A.cl _)
      (diffZ B n).toAddMonoidHom (B.cl _).toAddMonoidHom
      (A.cl_surj _) (B.cl_surj _) (exact_cl A n) (exact_cl B n)
      (fun x y => Subtype.ext ((a x).commute y)) (fun x y => ((a x).h_cl y).symm)

private def scaleMap (a : A.Map φ B) (s : S) : A.Map φ B where
  f n := s • a.f n
  commute x := by rw [LinearMap.smul_apply,map_smul,a.commute]; rfl

lemma Map.bc [Algebra R S] [Module.Flat R S] (a : A.Map (algebraMap R S) B)
    (h : ∀ n, IsBC (a.f n)) (n : ℕ) : IsBC (a.h n) := by
  rw [← Paired.iff_isBC, ← show (fun s y => (scaleMap a s).h n y) = _ from
    funext fun s => funext fun y => Map.h_smul (b := a) (r := s) (fun _ => rfl) y]
  exact paired_h _ (fun i => (Paired.iff_isBC _).mpr (h i)) n

end Cx

end Conjectures.Bsd.SeedEcTower.AG

end

end

end
