import Mathlib
import Conjectures.ArxivProblems.GeneralizedPaleyStability

/-!
# Minimum and second support in square-order Paley graphs

Goryainov, Masley and Shalaginov, arXiv:2102.03822v3, Problem 2, ask for
the minimizers. Here we also give the exact second distinct support size
for prime parameters at least five. The witnesses exist over all odd
prime powers. No intervening-support assertion is made for nonprimes.

The standard examples and optimality go back to Goryainov, Kabanov,
Shalaginov and Valyuzhenich, arXiv:1801.00438, Theorem 2. See also
De Bruyn et al., arXiv:2611.25727. The coherent-set geometry of the
minimum follows from Blokhuis and appears in Haemers, Regular 2-Graphs
and Extensions of Partial Geometries, Case 2. We use SquareSupport.large
from the approved GeneralizedPaleyStability module, also when q is three.

Couvreur, Differential approach for the study of duals of algebraic-geometric
codes on surfaces, Proposition 4.1(iii), gives an alternative route to the
small-support geometry on the elliptic quadric. Below we prove what is
needed directly, using only rectangular rank growth and conjugation.

* Rect, RectRank and RectWeights prove the dimension estimate. RectCircle
  turns one rank drop into a norm equation.
* The character-matrix calculation gives both attainments and the full
  classification at equality with the minimum.
* Transfer preserves all integer linear identities on a complex vector.
  Lucas' theorem gives the rectangle of surviving moments. Extra signed
  rows prevent a spurious change of sign on reduction. Two distinct
  circles cannot fit inside the proposed small support.

The rectangular moment input, the use of sign orthogonality and the
two-circle construction benefited from a separate Codex reading of a
weaker preliminary bound. The present theorem and proof supersede it.
-/

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

namespace Rect

open Module Submodule

variable {I : Type*} {x y : I → E} {a b i j m : ℕ}

/-- Evaluation of the full rectangle of exponents, including the boundary. -/
def box (x y : I → E) (a b : ℕ) : Submodule E (I → E) :=
  span E {z | ∃ i ≤ a, ∃ j ≤ b, x ^ i * y ^ j = z}

lemma mon (x y : I → E) (hi : i ≤ a) (hj : j ≤ b) :
    x ^ i * y ^ j ∈ box x y a b :=
  subset_span ⟨i, hi, j, hj, rfl⟩

lemma unit (x y : I → E) (a b : ℕ) : 1 ∈ box x y a b := by
  simpa using mon x y (Nat.zero_le a) (Nat.zero_le b)

lemma box_le {V : Submodule E (I → E)} :
    box x y a b ≤ V ↔ ∀ i ≤ a, ∀ j ≤ b, x ^ i * y ^ j ∈ V := by
  constructor
  · exact fun h _ hi _ hj => h (mon x y hi hj)
  · intro h
    refine span_le.mpr ?_
    rintro _ ⟨i,hi,j,hj,rfl⟩
    exact h i hi j hj

lemma inc (x y : I → E) (hi : i ≤ a) (hj : j ≤ b) :
    box x y i j ≤ box x y a b :=
  box_le.mpr fun _ hi' _ hj' => mon x y (hi'.trans hi) (hj'.trans hj)

lemma swap (x y : I → E) (a b : ℕ) : box x y a b = box y x b a := by
  apply le_antisymm <;> refine box_le.mpr fun i hi j hj => ?_
  · rw [mul_comm]; exact mon y x hj hi
  · rw [mul_comm]; exact mon x y hj hi

lemma grow (x y : I → E) (a b : ℕ) :
    box x y (a+1) b = box x y a b ⊔ (box x y a b).map (LinearMap.mul E _ x) := by
  apply le_antisymm
  · refine box_le.mpr fun i hi j hj => ?_
    cases i with
    | zero => exact mem_sup_left (mon x y (Nat.zero_le a) hj)
    | succ k =>
      refine mem_sup_right ⟨_,mon x y (Nat.le_of_succ_le_succ hi) hj,?_⟩
      change x * (x ^ k * y ^ j) = _
      rw [← mul_assoc, ← pow_succ']
  · refine sup_le (inc x y (Nat.le_succ a) le_rfl) (map_le_iff_le_comap.mpr ?_)
    refine box_le.mpr fun i hi j hj => ?_
    change x * (x ^ i * y ^ j) ∈ box x y (a+1) b
    rw [← mul_assoc, ← pow_succ']
    exact mon x y (Nat.succ_le_succ hi) hj

lemma grow' (x y : I → E) (a b : ℕ) :
    box x y a (b+1) = box x y a b ⊔ (box x y a b).map (LinearMap.mul E _ y) := by
  rw [swap x y a (b+1), grow, swap y x b a]

lemma prod {f g : I → E} (hf : f ∈ box x y a b) (hg : g ∈ box x y i j) :
    f * g ∈ box x y (a+i) (b+j) := by
  let V := box x y (a+i) (b+j)
  have h : box x y a b ≤ V.comap (LinearMap.mul E _ g) := by
    refine box_le.mpr fun s hs t ht => ?_
    change g * _ ∈ V
    rw [mul_comm]
    suffices box x y i j ≤ V.comap (LinearMap.mul E _ (x ^ s * y ^ t)) from this hg
    refine box_le.mpr fun u hu v hv => ?_
    change _ * _ ∈ V
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
    exact mon x y (Nat.add_le_add hs hu) (Nat.add_le_add ht hv)
  rw [mul_comm]
  exact h hf


variable [Fintype I]

/-- A stable space containing 1 separates every individual point. -/
lemma stable {W : Submodule E (I → E)} (hx : Function.Injective x) (h : 1 ∈ W)
    (ha : ∀ f ∈ W, x * f ∈ W) : W = ⊤ := by
  classical
  have aux (s : Finset I) : (∏ i ∈ s, (x - x i • (1 : I → E))) ∈ W := by
    induction s using Finset.induction_on with
    | empty => simpa
    | @insert i s hi ih =>
      rw [prod_insert hi, sub_mul, smul_mul_assoc, one_mul]
      exact W.sub_mem (ha _ ih) (W.smul_mem _ ih)
  apply eq_top_iff.mpr
  intro f _
  have hs (i : I) : (Pi.single i (f i) : I → E) ∈ W := by
    let g := ∏ j ∈ univ.erase i, (x - x j • (1 : I → E))
    have hi : g i ≠ 0 := by
      simp only [g, Finset.prod_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
      exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm)
    convert W.smul_mem (f i / g i) (aux (univ.erase i)) using 1
    change _ = _ • g
    ext j
    by_cases hj : j = i
    · subst j; simp [hi]
    have hz : g j = 0 := by
      simp only [g, Finset.prod_apply]
      apply prod_eq_zero (mem_erase.mpr ⟨hj,mem_univ j⟩)
      simp
    simp [hj, hz]
  have he : f = ∑ i, Pi.single i (f i) := by
    ext i
    rw [Finset.sum_apply, Fintype.sum_pi_single]
  rw [he]
  exact W.sum_mem fun i _ => hs i

lemma strict (hx : Function.Injective x) (ht : box x y a b ≠ ⊤) :
    finrank E (box x y a b) < finrank E (box x y (a+1) b) := by
  apply finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne (inc x y (Nat.le_succ a) le_rfl) fun he => ht ?_
  refine stable hx (unit x y a b) ?_
  intro f hf
  rw [he, grow]
  exact mem_sup_right ⟨f,hf,rfl⟩


lemma step {V W : Submodule E (I → E)} (g : (I → E) →ₗ[E] I → E)
    (hle : V ≤ W) (h : V.map g ≤ W) :
    finrank E (W ⊔ W.map g : Submodule E (I → E)) + finrank E V ≤
      2 * finrank E W := by
  obtain ⟨T,ht⟩ := V.exists_isCompl
  have he : V ⊔ T ⊓ W = W := by rw [← sup_inf_assoc_of_le T hle, ht.sup_eq_top, top_inf_eq]
  have hz : V ⊓ (T ⊓ W) = ⊥ := by rw [← inf_assoc, ht.inf_eq_bot, bot_inf_eq]
  have hd := finrank_sup_add_finrank_inf_eq V (T ⊓ W)
  rw [he, hz, finrank_bot, add_zero] at hd
  have hu : W ⊔ W.map g = W ⊔ (T ⊓ W).map g := by
    conv => lhs; rhs; rw [← he, Submodule.map_sup]
    rw [← sup_assoc, sup_eq_left.mpr h]
  rw [hu]
  have := finrank_sup_add_finrank_inf_eq W ((T ⊓ W).map g)
  have := finrank_map_le g (T ⊓ W)
  omega

lemma edge (x y : I → E) (i : ℕ) :
    finrank E (box x y (i+2) (i+1)) + finrank E (box x y i (i+1)) ≤
      2 * finrank E (box x y (i+1) (i+1)) := by
  rw [grow x y (i+1)]
  refine step _ (inc x y i.le_succ le_rfl) ?_
  rw [grow x y i]
  exact le_sup_right

lemma inter {W U V : Submodule E (I → E)} (hu : W ≤ U) (hv : W ≤ V)
    (h : finrank E U = finrank E W + 1) (he : finrank E U = finrank E V)
    (hne : U ≠ V) : U ⊓ V = W := by
  have ht : U ⊓ V < U :=
    lt_of_le_of_ne inf_le_left fun e =>
      hne (eq_of_le_of_finrank_le (inf_eq_left.mp e) he.ge)
  have := finrank_lt_finrank_of_lt ht
  exact (eq_of_le_of_finrank_le (le_inf hu hv) (by omega)).symm


lemma single_step {W U : Submodule E (I → E)} (hu : W ≤ U)
    (h : finrank E U = finrank E W + 1) {v : I → E} (hv : v ∈ U) (hn : v ∉ W) :
    W ⊔ E ∙ v = U := by
  apply eq_of_le_of_finrank_le (sup_le hu ((span_singleton_le_iff_mem _ _).mpr hv))
  have hs : W < W ⊔ E ∙ v :=
    lt_of_le_of_ne le_sup_left fun e =>
      hn ((span_singleton_le_iff_mem _ _).mp (e ▸ le_sup_right))
  have := finrank_lt_finrank_of_lt hs
  omega

omit [Fintype I] in
lemma first_power (hi : 1 ≤ i) (hi' :
    box x y (i+1) i ⊓ box x y i (i+1) = box x y i i)
    (h : box x y i i < box x y (i+1) i) :
    ∃ v ∈ box x y (i+1) i, v ∉ box x y i i ∧ y * v ∈ box x y (i+1) i := by
  have hn : x^(i+1) ∉ box x y i i := by
    intro hx
    apply h.not_ge
    have hm (j) (hj : j ≤ i) : x^(i+1)*y^j ∈ box x y i i := by
      induction j with
      | zero => simpa
      | succ k ih =>
        rw [← hi']
        refine ⟨mon x y le_rfl hj,?_⟩
        rw [grow']
        refine mem_sup_right ⟨_,ih (by omega),?_⟩
        change y * _ = _
        rw [mul_left_comm, pow_succ' y]
    refine box_le.mpr fun s hs t ht => ?_
    rcases hs.eq_or_lt with rfl | h'
    · exact hm t ht
    exact mon x y (Nat.le_of_lt_succ h') ht
  refine ⟨x^(i+1), ?_, hn, ?_⟩
  · simpa using mon x y (le_refl (i+1)) (Nat.zero_le i)
  · rw [mul_comm]
    simpa using mon x y (le_refl (i+1)) hi


/-- A one-dimensional side increment forces a small diagonal increment. -/
lemma small (hi : 1 ≤ i)
    (hs : finrank E (box x y (i+1) i) = finrank E (box x y i (i+1)))
    (h : finrank E (box x y (i+1) i) = finrank E (box x y i i) + 1) :
    finrank E (box x y (i+1) (i+1)) ≤ finrank E (box x y i i) + 2 := by
  let W := box x y i i
  let U := box x y (i+1) i
  let V := box x y i (i+1)
  let g := LinearMap.mul E (I → E) y
  have hu : W ≤ U := inc x y i.le_succ le_rfl
  have hv : W ≤ V := inc x y le_rfl i.le_succ
  have hg : W.map g ≤ V := by unfold V; rw [grow']; exact le_sup_right
  rw [grow' x y (i+1) i]
  change finrank E ↥(U ⊔ U.map g) ≤ finrank E W + 2
  change finrank E U = finrank E W + 1 at h
  change finrank E U = finrank E V at hs
  by_cases he : U = V
  · have := step g hu (hg.trans_eq he.symm)
    omega
  have hI := inter hu hv h hs he
  obtain ⟨v, h₁, h₂, h₃⟩ := first_power hi hI
    (lt_of_le_of_ne hu fun e => by change W = U at e; rw [e] at h; omega)
  have hv' : W ⊔ E ∙ v = U := single_step hu h h₁ h₂
  have hu' : U ⊔ U.map g ≤ U ⊔ V := by
    refine sup_le le_sup_left ?_
    conv => lhs; rw [← hv', Submodule.map_sup]
    refine sup_le (hg.trans le_sup_right) (map_le_iff_le_comap.mpr ?_)
    exact (span_singleton_le_iff_mem _ _).mpr (show g v ∈ U ⊔ V from mem_sup_left h₃)
  have hdim := finrank_sup_add_finrank_inf_eq U V
  rw [hI] at hdim
  have := finrank_mono hu'
  omega


omit [Fintype I] in
lemma smaller {V W : Submodule E (I → E)} (h : V ≤ W) (hw : W ≠ ⊤) : V ≠ ⊤ :=
  fun e => hw (eq_top_iff.mpr (e ▸ h))

lemma below (h : box x y a b ≠ ⊤) :
    finrank E (box x y a b) < Fintype.card I := by
  simpa [finrank_pi] using finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr h)

lemma steps (hx : Function.Injective x) (hy : Function.Injective y)
    (h : box x y (i+1) (i+1) ≠ ⊤) :
    finrank E (box x y i i) < finrank E (box x y (i+1) i) ∧
    finrank E (box x y (i+1) i) < finrank E (box x y (i+1) (i+1)) := by
  have h₁ := smaller (inc x y le_rfl i.le_succ) h
  refine ⟨strict hx (smaller (inc x y i.le_succ le_rfl) h₁), ?_⟩
  rw [swap] at h₁
  rw [swap x y (i+1) i, swap x y (i+1) (i+1)]
  exact strict hy h₁

lemma low (hx : Function.Injective x) (hy : Function.Injective y)
    (h : box x y m m ≠ ⊤) :
    2*m+1 ≤ finrank E (box x y m m) := by
  induction m with
  | zero =>
    have hb := below h
    have : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    have hu := finrank_mono ((span_singleton_le_iff_mem _ _).mpr (unit x y 0 0))
    rw [finrank_span_singleton one_ne_zero] at hu
    exact hu
  | succ i ih =>
    have ht : box x y i i ≠ ⊤ := smaller (inc x y i.le_succ i.le_succ) h
    have := ih ht
    obtain ⟨hp,hq⟩ := steps hx hy h
    omega


/-- Propagate two independent side conditions down the diagonal. -/
lemma descent (hx : Function.Injective x) (hy : Function.Injective y)
    (hs : ∀ j, finrank E (box x y (j+1) j) = finrank E (box x y j (j+1)))
    (h₁ : 4 ≤ finrank E (box x y 1 1)) (hi : 1 ≤ i)
    (ht : box x y (i+1) (i+1) ≠ ⊤)
    (hd : finrank E (box x y i i) + 3 ≤ finrank E (box x y (i+1) (i+1))) :
    4*i ≤ finrank E (box x y i i) ∧
    finrank E (box x y i i) + 2 ≤ finrank E (box x y (i+1) i) := by
  induction i, hi using Nat.le_induction with
  | base =>
    have h := (steps hx hy ht).1
    have hh := small (le_refl 1) (hs 1)
    omega
  | succ i hi ih =>
    have h := (steps hx hy ht).1
    have hh := small (Nat.le_succ_of_le hi) (hs (i+1))
    have ha := edge x y i
    rw [show i+2 = i+1+1 by rfl] at ha
    have hz := hs i
    have ht' := smaller (inc x y (Nat.le_succ (i+1)) (Nat.le_succ (i+1))) ht
    have he := (steps hx hy ht').1
    simp only [Nat.succ_eq_add_one] at hh
    have hab := ih ht' (by omega)
    omega

end Rect
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

namespace Rect

open Module Submodule

variable {I : Type*} {x y : I → E} {a b i j m : ℕ}

lemma conj_mem (σ : E →+* E) {w : I → E} (h : w ∈ box x y a b) :
    σ ∘ w ∈ box (σ ∘ x) (σ ∘ y) a b := by
  unfold box at h
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨s,hs,t,ht,rfl⟩ := hf
    convert mon (σ ∘ x) (σ ∘ y) hs ht using 1
    ext z
    simp
  | zero =>
    rw [show σ ∘ (0 : I → E) = 0 by ext; simp]
    exact zero_mem _
  | add f g _ _ hf hg =>
    convert add_mem hf hg using 1
    ext z
    simp
  | smul r f _ hf =>
    convert (box (σ ∘ x) (σ ∘ y) a b).smul_mem (σ r) hf using 1
    ext z
    simp

variable [Fintype I]

lemma conj_le [Fintype E] (σ : E →+* E) (hx : σ ∘ x = y) (hy : σ ∘ y = x) (a b : ℕ) :
    finrank E (box x y a b) ≤ finrank E (box x y b a) := by
  let f : box x y a b → box x y b a := fun w =>
    ⟨σ ∘ w.val,by simpa only [hx,hy,swap y x] using conj_mem σ w.property⟩
  have hf : Function.Injective f := by
    intro w z he
    ext t
    exact σ.injective (congrFun (congrArg Subtype.val he) t)
  have h := Nat.card_le_card_of_injective f hf
  rw [Module.natCard_eq_pow_finrank (K := E) (V := ↥(box x y a b)),
      Module.natCard_eq_pow_finrank (K := E) (V := ↥(box x y b a))] at h
  exact (Nat.pow_le_pow_iff_right (a := Nat.card E) (by rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card)).mp h

section
variable [DecidableEq I]

lemma pair_bound {V W : Submodule E (I → E)} (φ : Module.Dual E (I → E))
    (hn : ∀ z, φ (Pi.single z 1) ≠ 0)
    (hp : ∀ f ∈ V, ∀ g ∈ W, φ (f * g) = 0) :
    finrank E V + finrank E W ≤ Fintype.card I := by
  let G : (I → E) →ₗ[E] Module.Dual E (I → E) :=
    (LinearMap.compRight E φ).comp (LinearMap.mul E _)
  have hg : Function.Injective G := by
    intro f g he
    ext t
    have eq : φ (f * Pi.single t 1) = φ (g * Pi.single t 1) :=
      DFunLike.congr_fun he (Pi.single t 1)
    have ev (u : I → E) : u * Pi.single t 1 = u t • Pi.single t (1:E) := by
      ext j; by_cases hj : j = t <;> simp [hj]
    rw [ev, ev, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at eq
    exact mul_right_cancel₀ (hn _) eq
  have hr : LinearMap.range (G.comp V.subtype) ≤ W.dualAnnihilator := by
    rintro _ ⟨v,rfl⟩
    exact (mem_dualAnnihilator _).mpr (hp _ v.property)
  have hs := finrank_mono hr
  have hin : Function.Injective (G.comp V.subtype) := fun _ _ e => Subtype.ext (hg e)
  rw [LinearMap.finrank_range_of_inj hin] at hs
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_pi] at this
  omega


/-- If deleting any point kills all relations, the last rank is one short. -/
lemma codim [Nonempty I] {W : Submodule E (I → E)}
    (hmin : ∀ ψ ∈ W.dualAnnihilator, ∀ z, ψ (Pi.single z 1) = 0 → ψ = 0) :
    Fintype.card I ≤ finrank E W + 1 := by
  obtain ⟨t⟩ := (inferInstance : Nonempty I)
  let e : W.dualAnnihilator →ₗ[E] E :=
    (LinearMap.applyₗ (Pi.single t (1:E))).comp W.dualAnnihilator.subtype
  have hin : Function.Injective e := by
    intro f g he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hmin _ (W.dualAnnihilator.sub_mem f.property g.property) t
    exact sub_eq_zero.mpr he
  have h := LinearMap.finrank_le_finrank_of_injective hin
  have := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  rw [finrank_pi] at this
  rw [finrank_self] at h
  omega

theorem narrow [Nonempty I] [Fintype E] (σ : E →+* E)
    (hx : Function.Injective x) (hxy : σ ∘ x = y) (hyx : σ ∘ y = x)
    (hm : 2 ≤ m) (hn : Fintype.card I < 4*m)
    (ht : box x y m m ≠ ⊤)
    (hmin : ∀ ψ ∈ (box x y m m).dualAnnihilator, ∀ z, ψ (Pi.single z 1) = 0 → ψ = 0) :
    finrank E (box x y 1 1) ≤ 3 := by
  by_contra! h
  obtain _ | i := m
  · omega
  have ht' : box x y (i+1) (i+1) < ⊤ := lt_top_iff_ne_top.mpr ht
  obtain ⟨φ,hφ,hk⟩ := exists_le_ker_of_lt_top _ ht'
  have hd : φ ∈ (box x y (i+1) (i+1)).dualAnnihilator :=
    (mem_dualAnnihilator _).mpr fun _ hv => hk hv
  have hb : finrank E (box x y 1 1) + finrank E (box x y i i) ≤ Fintype.card I := by
    apply pair_bound φ (fun t hz => hφ (hmin φ hd t hz))
    intro u hu v hv
    apply hk
    simpa only [add_comm 1 i] using prod hu hv
  have hy : Function.Injective y := by rw [← hxy]; exact σ.injective.comp hx
  have hs (j : ℕ) := le_antisymm (conj_le σ hxy hyx (j+1) j) (conj_le σ hxy hyx j (j+1))
  have hc := codim hmin
  have hh := (descent hx hy hs h (by omega : 1 ≤ i) ht (by omega)).1
  omega

end
end Rect
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

/-- Support as a finite set, uniform for the three coefficient rings. -/
def marks {I B : Type*} [Fintype I] [Zero B] (f : I → B) : Finset I := by
  classical
  exact univ.filter fun t => f t ≠ 0

@[simp] lemma marked {I B : Type*} [Fintype I] [Zero B] (f : I → B) (t : I) :
    t ∈ marks f ↔ f t ≠ 0 := by
  classical
  simp [marks]

lemma has_mark {I B : Type*} [Fintype I] [Zero B] {f : I → B} (h : f ≠ 0) :
    (marks f).Nonempty := by
  obtain ⟨t,ht⟩ := Function.ne_iff.mp h
  exact ⟨t,(marked _ _).mpr ht⟩

namespace Rect

open Module Submodule
variable [Fintype E] {q m : ℕ} {w : E → E}

/-- A moment relation in a square box. -/
def Relation (q m : ℕ) (w : E → E) : Prop :=
  ∀ i ≤ m, ∀ j ≤ m, ∑ z, w z * (z ^ i * (z ^ q) ^ j) = 0

def grid (q m : ℕ) (T : Finset E) : Submodule E (T → E) :=
  box (fun z => z.val) (fun z => z.val ^ q) m m

lemma on_support (w : E → E) (f : E → E) :
    ∑ z : marks w, w z * f z = ∑ z, w z * f z := by
  classical
  rw [sum_coe_sort (f := fun z => w z * f z)]
  refine sum_subset (subset_univ _) fun z _ hz => ?_
  rw [marked, not_not] at hz
  rw [hz, zero_mul]

lemma deficient (hw : w ≠ 0) (h : Relation q m w) : grid q m (marks w) ≠ ⊤ := by
  classical
  let φ : Module.Dual E (↥(marks w) → E) :=
    { toFun := fun f => ∑ z : marks w, w z * f z
      map_add' := by intro x y; simp [mul_add,sum_add_distrib]
      map_smul' := by intro c u; simp [Finset.mul_sum,mul_left_comm] }
  have he : grid q m (marks w) ≤ LinearMap.ker φ := by
    refine box_le.mpr fun i hi j hj => ?_
    change ∑ z : marks w, w z * (z.val ^ i * (z.val ^ q) ^ j) = 0
    exact (on_support w (fun z => z^i*(z^q)^j)).trans (h i hi j hj)
  obtain ⟨z,hz⟩ := has_mark hw
  let t : marks w := ⟨z,hz⟩
  intro ht
  rw [ht] at he
  have hz' : φ (Pi.single t 1) = 0 := he (mem_top)
  change ∑ u : marks w, w u * (Pi.single t (1:E) : ↥(marks w) → E) u = 0 at hz'
  simp [Pi.single_apply] at hz'
  exact (marked _ _).mp hz hz'

section
variable [DecidableEq E] {T : Finset E}

def weights (ψ : Module.Dual E (T → E)) (z : E) : E :=
  if h : z ∈ T then ψ (Pi.single ⟨z,h⟩ 1) else 0

lemma weighted (ψ : Module.Dual E (T → E)) (f : E → E) :
    ∑ z, weights ψ z * f z = ψ (fun t => f t) := by
  rw [← sum_subset (subset_univ T) (f := fun z => weights ψ z * f z)
      (fun z _ hz => by simp [weights, hz]), ← sum_coe_sort]
  have he : (fun t : T => f t) = ∑ z : T, (f z : E) • Pi.single z (1:E) := by
    ext t
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum]
  apply sum_congr rfl
  intro z _
  simp [weights, z.property,mul_comm]


lemma weights_zero (ψ : Module.Dual E (T → E)) (hw : weights ψ = 0) : ψ = 0 := by
  apply LinearMap.ext
  intro f
  have := weighted ψ (fun z => if hz : z ∈ T then f ⟨z,hz⟩ else 0)
  simpa [hw] using this.symm

lemma annihilator (h : ∀ v : E → E, v ≠ 0 → Relation q m v →
    marks v ⊆ T → T.card ≤ (marks v).card)
    (ψ : Module.Dual E (T → E)) (hp : ψ ∈ (grid q m T).dualAnnihilator)
    (z : T) (hz : ψ (Pi.single z 1) = 0) : ψ = 0 := by
  apply weights_zero
  by_contra hn
  have ha : Relation q m (weights ψ) := by
    intro i hi j hj
    rw [weighted ψ (fun t => t^i*(t^q)^j)]
    exact (mem_dualAnnihilator _).mp hp _ (mon _ _ hi hj)
  have ht : marks (weights ψ) ⊆ T := by
    intro t ht
    by_contra he
    exact (marked _ _).mp ht (by simp [weights, he])
  have hc := h _ hn ha ht
  have hm : z.val ∈ marks (weights ψ) := (eq_of_subset_of_card_le ht hc).symm ▸ z.property
  exact (marked _ _).mp hm (by simp [weights,z.property,hz])

end

theorem sparse (σ : E →+* E)
    (hσ : ∀ t, σ t = t ^ q) (hs : ∀ t, σ (t ^ q) = t)
    (hm : 2 ≤ m) (hw : w ≠ 0) (hr : Relation q m w) (hn : (marks w).card < 4*m) :
    ∃ T ⊆ marks w, 2*m+2 ≤ T.card ∧ finrank E (grid q 1 T) ≤ 3 := by
  classical
  let A := univ.filter fun v : E → E => v ≠ 0 ∧ Relation q m v ∧ marks v ⊆ marks w
  obtain ⟨v,hv,hmin⟩ := exists_min_image A (fun v => (marks v).card)
    ⟨w, mem_filter.mpr ⟨mem_univ w,hw,hr,Subset.rfl⟩⟩
  obtain ⟨hv',hr',hh⟩ := (mem_filter.mp hv).2
  have ha (u : E → E) (hu : u ≠ 0) (hru : Relation q m u) (ht : marks u ⊆ marks v) :
      (marks v).card ≤ (marks u).card :=
    hmin _ (mem_filter.mpr ⟨mem_univ _, hu, hru, ht.trans hh⟩)
  have : Nonempty ↥(marks v) := (has_mark hv').to_subtype
  let x : marks v → E := Subtype.val
  let y : marks v → E := fun t => t.val^q
  have hx : Function.Injective x := Subtype.val_injective
  have hy : σ ∘ x = y := funext fun _ => hσ _
  have ht : box x y m m ≠ ⊤ := deficient hv' hr'
  refine ⟨marks v, hh, ?_, ?_⟩
  · have h₁ := below ht
    have h₂ := low hx (by rw [← hy]; exact σ.injective.comp hx) ht
    rw [Fintype.card_coe] at h₁
    omega
  · refine narrow σ hx hy (funext fun t => hs _) hm ?_ ht (annihilator ha)
    rw [Fintype.card_coe]
    exact (card_le_card hh).trans_lt hn

end Rect
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

namespace Rect

open Module Submodule

variable {I : Type*} {x y : I → E} {a b i j m : ℕ}

open Polynomial

variable {T : Finset E} {q : ℕ}

def plane (q : ℕ) (T : Finset E) : E × E × E →ₗ[E] (T → E) where
  toFun h t := h.1 + h.2.1*t + h.2.2*t.val^q
  map_add' f g := by ext; simp; ring
  map_smul' c f := by ext; simp; ring

lemma plane_inj (hq : 1 < q) (ht : q < T.card) : Function.Injective (plane q T) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨a,b,c⟩ h
  let P := C a + C b*X + C c*X^q
  have hd : P.natDegree ≤ q := by
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp;omega))
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have he : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P (Subtype.val_injective (p := fun z => z ∈ T))
    · intro t
      simpa [P,plane] using congrFun h t
    · rw [Fintype.card_coe]
      exact hd.trans_lt ht
  have h₁ := congrArg (fun f : E[X] => f.coeff 0) he
  have h₂ := congrArg (fun f : E[X] => f.coeff 1) he
  have h₃ := congrArg (fun f : E[X] => f.coeff q) he
  have hq' : q ≠ 0 := by omega
  simp [P,coeff_C_mul,coeff_X,coeff_X_pow,Ne.symm hq',hq.ne] at h₁ h₂ h₃
  simp [h₁,h₂]
  simpa [h₁,h₂] using h₃

lemma plane_mem (q : ℕ) (T : Finset E) :
    LinearMap.range (plane q T) ≤ grid q 1 T := by
  rintro f ⟨⟨a,b,c⟩,rfl⟩
  let x : T → E := Subtype.val
  let y : T → E := fun z => z.val ^ q
  have hx : x ∈ box x y 1 1 := by
    simpa using mon x y (le_refl 1) (Nat.zero_le 1)
  have hy : y ∈ box x y 1 1 := by
    simpa using mon x y (Nat.zero_le 1) (le_refl 1)
  have he : plane q T (a,b,c) = a • (1 : T → E) + b • x + c • y := by
    ext; simp [x,y,plane]
  rw [he]
  exact add_mem (add_mem ((box x y 1 1).smul_mem a (unit _ _ _ _))
    ((box x y 1 1).smul_mem b hx)) ((box x y 1 1).smul_mem c hy)


lemma norm_const (σ : E →+* E) (hσ : ∀ z, σ z = z^q) (hσ' : ∀ z, σ (z^q) = z)
    (hq : 1 < q) (ht : q < T.card) (hd : finrank E (grid q 1 T) ≤ 3) :
    ∃ c b : E, ∀ z ∈ T, (z-c)^(q+1) = b := by
  have hin := plane_inj hq ht
  have he : LinearMap.range (plane q T) = grid q 1 T := by
    refine eq_of_le_of_finrank_le (plane_mem q T) ?_
    rw [LinearMap.finrank_range_of_inj hin, finrank_prod, finrank_prod, finrank_self]
    exact hd
  let x : T → E := Subtype.val
  let y : T → E := fun z => z.val ^ q
  have hm : x*y ∈ LinearMap.range (plane q T) := by
    rw [he,grid]
    simpa only [pow_one] using mon x y (le_refl 1) (le_refl 1)
  obtain ⟨⟨a,b,c⟩,ha⟩ := hm
  have ha' (t : T) : a+b*t.val+c*t.val^q = t.val*t.val^q := congrFun ha t
  have hc : plane q T (σ a, σ c, σ b) = x*y := by
    ext t
    change σ a + σ c*t.val + σ b*t.val^q = t.val*t.val^q
    have hv := congrArg σ (ha' t)
    rw [map_add, map_add, map_mul, map_mul, map_mul, hσ', hσ t.val] at hv
    linear_combination hv
  have hb : c^q = b := (hσ c).symm.trans (congrArg (fun z => z.2.1) (hin (hc.trans ha.symm)))
  refine ⟨c,a+b*c,fun z hz => ?_⟩
  rw [pow_succ, ← hσ, map_sub, hσ, hσ c, hb]
  have hv : a+b*z+c*z^q = z*z^q := ha' ⟨z,hz⟩
  linear_combination -hv

end Rect
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

/-- Here the order parameter is the square root of the field size. -/
structure OrderData (E : Type*) [Field E] [Fintype E] (q : ℕ) : Prop where
  size : Fintype.card E = q^2
  power : IsPrimePow q
  odd : Odd q

variable {q : ℕ}

/-- Character on the norm-one group. Its value elsewhere is unused. -/
def parity [DecidableEq E] (q : ℕ) (z : E) : ℤ :=
  if z^((q+1)/2) = 1 then 1 else -1

def PM (e : ℤ) : Prop := e = 1 ∨ e = -1

lemma PM.ne {e : ℤ} (h : PM e) : e ≠ 0 := by rcases h with rfl|rfl <;> decide
lemma PM.sq {e : ℤ} (h : PM e) : e*e = 1 := by rcases h with rfl|rfl <;> decide
lemma PM.mul {e f : ℤ} (h : PM e) (g : PM f) : PM (e*f) := by
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> unfold PM <;> decide

variable [Fintype E]

namespace OrderData

variable (D : OrderData E q) {x y z : E}
include D

lemma large : 3 ≤ q := by
  have h := D.power.one_lt
  obtain ⟨k,hk⟩ := D.odd
  omega

lemma half : 2*((q+1)/2) = q+1 := by
  obtain ⟨k,hk⟩ := D.odd
  omega

lemma char_eq {p k : ℕ} (hp : p.Prime) (h : q = p^k) : ringChar E = p := by
  obtain ⟨m, hm, he⟩ := FiniteField.card E (ringChar E)
  rw [D.size,h, ← pow_mul] at he
  apply (Nat.prime_dvd_prime_iff_eq hm hp).mp
  apply hm.dvd_of_dvd_pow (n := k*2)
  rw [he]
  exact dvd_pow_self _ m.ne_zero

lemma odd_char : ringChar E ≠ 2 := by
  obtain ⟨p,n,hp,hn,h⟩ := (isPrimePow_nat_iff _).mp D.power
  rw [D.char_eq hp h.symm]
  intro h₂
  exact (Nat.not_even_iff_odd.mpr D.odd) (even_iff_two_dvd.mpr
    (by rw [← h,h₂]; exact dvd_pow_self _ hn.ne'))

lemma conj : ∃ σ : E →+* E, ∀ x, σ x = x^q := by
  obtain ⟨p,n,hp,_,h⟩ := (isPrimePow_nat_iff _).mp D.power
  have : Fact p.Prime := ⟨hp⟩
  have : CharP E p := by rw [← D.char_eq hp h.symm]; exact ringChar.charP E
  exact ⟨iterateFrobenius E p n,fun x => by rw [iterateFrobenius_def,h]⟩

lemma sub (x y : E) : (x-y)^q = x^q - y^q := by
  obtain ⟨σ,hσ⟩ := D.conj
  rw [← hσ, map_sub, hσ, hσ]

lemma twice (x : E) : (x^q)^q = x := by
  rw [← pow_mul, ← pow_two, ← D.size, FiniteField.pow_card]

lemma units : Nat.card Eˣ = (q-1)*(q+1) := by
  have h := D.large
  rw [Nat.card_units,Nat.card_eq_fintype_card,D.size,Nat.sub_mul]
  simp only [one_mul,Nat.mul_add,mul_one,pow_two]
  omega

lemma exp : Fintype.card E / 2 = (q-1)*((q+1)/2) := by
  have hh := D.units
  rw [Nat.card_units,Nat.card_eq_fintype_card] at hh
  have ho := D.half
  have he : 2*((q-1)*((q+1)/2)) = Fintype.card E - 1 := by
    rw [mul_left_comm,ho,hh]
  have := Fintype.card_pos (α := E)
  omega


end OrderData

variable [DecidableEq E] {x y z : E}

def roots (E : Type*) [Field E] [Fintype E] [DecidableEq E] (q : ℕ) :=
  univ.filter (fun z : E => z^(q+1) = 1)

@[simp] lemma root : z ∈ roots E q ↔ z^(q+1) = 1 := by simp [roots]

lemma root_ne (h : z ∈ roots E q) : z ≠ 0 := by
  intro e
  simp [e] at h

lemma root_inv (h : z ∈ roots E q) : z^q = z⁻¹ := by
  rw [← mul_eq_one_iff_eq_inv₀ (root_ne h), ← pow_succ]
  exact root.mp h

omit [Fintype E] in
lemma pm (z : E) (q : ℕ) : PM (parity q z) := by
  unfold parity PM
  split <;> simp

namespace OrderData

variable (D : OrderData E q)
include D

lemma count : (roots E q).card = q+1 := by
  have h := D.large
  have he : roots E q = Polynomial.nthRootsFinset (q+1) (1:E) := by
    ext z; rw [root, Polynomial.mem_nthRootsFinset (by omega)]
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Eˣ)
  have hz : orderOf (g.val ^ (q-1)) = q+1 := by
    rw [orderOf_pow_of_dvd (by omega) (by rw [orderOf_units,hg,D.units]; exact dvd_mul_right _ _),
        orderOf_units,hg,D.units,Nat.mul_div_cancel_left _ (by omega)]
  rw [he]
  exact (hz ▸ IsPrimitiveRoot.orderOf (g.val^(q-1)) :
    IsPrimitiveRoot (g.val^(q-1)) (q+1)).card_nthRootsFinset

lemma dir_mem (hx : x ≠ 0) : x^(q-1) ∈ roots E q := by
  have h := D.units
  rw [Nat.card_units,Nat.card_eq_fintype_card] at h
  rw [root, ← pow_mul, ← h, FiniteField.pow_card_sub_one_eq_one _ hx]

lemma direction (h : z ∈ roots E q) : ∃ v : E, v ≠ 0 ∧ v^(q-1) = z := by
  let u := Units.mk0 z (root_ne h)
  obtain ⟨v,hv⟩ := (SquareSupport.cyclic_root D.units u).mpr (by
    apply Units.ext
    simpa [u] using root.mp h)
  exact ⟨v.val,v.ne_zero,by simpa [u] using congrArg Units.val hv⟩

lemma chi (hx : x ≠ 0) : quadraticChar E x = parity q (x^(q-1)) := by
  rw [quadraticChar_eq_pow_of_char_ne_two D.odd_char hx, D.exp,pow_mul]
  rfl

lemma neg_one : quadraticChar E (-1) = 1 := by
  have h : Even (q-1) := by
    obtain ⟨k,hk⟩ := D.odd
    exact ⟨k,by omega⟩
  rw [D.chi (neg_ne_zero.mpr one_ne_zero), h.neg_one_pow]
  simp [parity]

lemma symm (x y : E) : quadraticChar E (x-y) = quadraticChar E (y-x) := by
  rw [← neg_sub y x, ← neg_one_mul, map_mul, D.neg_one, one_mul]

lemma pm_mul (hx : x ∈ roots E q) (hy : y ∈ roots E q) :
    parity q (x*y) = parity q x * parity q y := by
  obtain ⟨u,hu,rfl⟩ := D.direction hx
  obtain ⟨v,hv,rfl⟩ := D.direction hy
  rw [← mul_pow, ← D.chi (mul_ne_zero hu hv), ← D.chi hu, ← D.chi hv,map_mul]


lemma neg_root : (-1:E) ∈ roots E q := by
  rw [root]
  have he : Even (q+1) := ⟨(q+1)/2,by rw [← two_mul, D.half]⟩
  exact he.neg_one_pow

lemma pm_inv (hx : x ∈ roots E q) : parity q x⁻¹ = parity q x := by
  have hi : x⁻¹ ∈ roots E q := by rw [root, inv_pow,root.mp hx, inv_one]
  have h := D.pm_mul hi hx
  rw [inv_mul_cancel₀ (root_ne hx), show parity q (1:E) = 1 by simp [parity]] at h
  exact mul_right_cancel₀ (pm x q).ne (h.symm.trans (pm x q).sq.symm)

lemma sign_eq (hx : x ≠ 0) :
    parity q (-(x^(q-1))) = parity q (-1:E) * quadraticChar E x := by
  rw [← neg_one_mul, D.pm_mul D.neg_root (D.dir_mem hx), D.chi hx]

lemma sign_exists {e : ℤ} (he : PM e) :
    ∃ u : E, u ≠ 0 ∧ parity q (-(u^(q-1))) = e := by
  rcases ((pm (-1:E) q).mul he) with h|h
  · refine ⟨1,one_ne_zero,?_⟩
    rw [D.sign_eq one_ne_zero,map_one,mul_one]
    calc
      _ = parity q (-1:E)*(parity q (-1:E)*e) := by rw [h,mul_one]
      _ = _ := by rw [← mul_assoc,(pm _ _).sq,one_mul]
  obtain ⟨z,hz⟩ := quadraticChar_exists_neg_one (F := E) D.odd_char
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  exact ⟨z,hn,by rw [D.sign_eq hn,hz,← h,← mul_assoc,(pm _ _).sq,one_mul]⟩

lemma sum_zero : ∑ t ∈ roots E q, parity q t = 0 := by
  obtain ⟨z, hz⟩ := quadraticChar_exists_neg_one (F := E) D.odd_char
  have hn : z ≠ 0 := by rintro rfl; simp at hz
  let t := z^(q-1)
  have ht : t ∈ roots E q := D.dir_mem hn
  have hh : (roots E q).image (t * ·) = roots E q := by
    have hi : Function.Injective (t * ·) := mul_right_injective₀ (root_ne ht)
    refine eq_of_subset_of_card_le ?_ (card_image_of_injective _ hi).ge
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    rw [root, mul_pow, root.mp ht, root.mp hb, mul_one]
  have he : ∑ a ∈ roots E q, parity q a = ∑ a ∈ roots E q, (-1:ℤ)*parity q a := by
    conv => lhs; rw [← hh,sum_image (mul_right_injective₀ (root_ne ht)).injOn]
    exact sum_congr rfl fun a ha => by rw [D.pm_mul ht ha, ← D.chi hn, hz]
  rw [← Finset.mul_sum] at he
  omega

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}

def oval (q : ℕ) (c u : E) : Finset E := (roots E q).image fun t => c+u*t

omit [Fintype E] [DecidableEq E] in
lemma param_inj (c : E) (hu : u ≠ 0) : Function.Injective (fun t => c+u*t) :=
  fun _ _ h => mul_left_cancel₀ hu (add_left_cancel h)

lemma param_mem (c u : E) (ht : z ∈ roots E q) : c+u*z ∈ oval q c u :=
  mem_image_of_mem _ ht

lemma mem_oval (hu : u ≠ 0) : x ∈ oval q c u ↔ (x-c)/u ∈ roots E q := by
  constructor
  · intro h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    rwa [add_sub_cancel_left, mul_div_cancel_left₀ _ hu]
  intro h
  exact mem_image.mpr ⟨_,h,by rw [mul_div_cancel₀ _ hu,add_sub_cancel]⟩

lemma on_oval (hu : u ≠ 0) : x ∈ oval q c u ↔ (x-c)^(q+1) = u^(q+1) := by
  rw [mem_oval hu,root,div_pow,div_eq_one_iff_eq (pow_ne_zero _ hu)]

namespace OrderData

open Polynomial

variable (D : OrderData E q)
include D

lemma oval_card (c : E) (hu : u ≠ 0) : (oval q c u).card = q+1 :=
  (card_image_of_injective _ (param_inj c hu)).trans D.count

lemma three {c' : E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : 2 < (oval q c u ∩ oval q c' v).card) : c = c' ∧ oval q c u = oval q c' v := by
  let T := oval q c u ∩ oval q c' v
  let a := c'-c
  let P := (C (u^(q+1)) - C (a^q)*X)*(X-C a) - C (v^(q+1))*X
  have he : P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun t : T => t.val-c) (fun _ _ h' => Subtype.ext (sub_left_inj.mp h'))
    · intro t
      obtain ⟨h₁,h₂⟩ := mem_inter.mp t.property
      have h₃ := (on_oval hu).mp h₁
      have h₄ : (t.val-c-a)^(q+1) = v^(q+1) := by
        rw [show t.val-c-a = t.val-c' by unfold a; ring]
        exact (on_oval hv).mp h₂
      simp only [P, eval_sub, eval_mul, eval_C, eval_X, ← h₃, ← h₄, pow_succ, D.sub]
      ring
    rw [Fintype.card_coe]
    apply lt_of_le_of_lt _ h
    unfold P
    apply (natDegree_sub_le _ _).trans
    refine max_le (natDegree_mul_le.trans ?_) ((natDegree_C_mul_le _ _).trans ?_)
    · exact Nat.add_le_add (b := 1) (d := 1)
        ((natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))))
        ((natDegree_sub_le _ _).trans (by simp))
    · simp
  have ha := congrArg (fun f : E[X] => f.eval 0) he
  simp [P,hu,a] at ha
  have hac : c = c' := sub_eq_zero.mp ha
  refine ⟨hac,?_⟩
  subst c'
  obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide : 0 < 2) h)
  have hh := ((on_oval hu).mp (mem_inter.mp hx).1).symm.trans
    ((on_oval hv).mp (mem_inter.mp hx).2)
  ext t
  rw [on_oval hu,on_oval hv,hh]


lemma unique {c' : E} {S : Finset E} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : S.card < 2*q) (h₁ : oval q c u ⊆ S) (h₂ : oval q c' v ⊆ S) :
    oval q c u = oval q c' v := by
  refine (D.three hu hv ?_).2
  have hh := card_le_card (union_subset h₁ h₂)
  have ht := card_union_add_card_inter (oval q c u) (oval q c' v)
  rw [D.oval_card _ hu, D.oval_card _ hv] at ht
  omega

lemma contains_oval {T : Finset E} (ht : q < T.card)
    {a b : E} (hb : ∀ t ∈ T, (t-a)^(q+1) = b) :
    ∃ u : E, u ≠ 0 ∧ T = oval q a u := by
  have h := D.large
  obtain ⟨z,hz,hn⟩ : ∃ z ∈ T, z ≠ a := by
    by_contra! hs
    have : T ⊆ {a} := fun t hm => mem_singleton.mpr (hs t hm)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  have hu := sub_ne_zero.mpr hn
  refine ⟨_,hu,eq_of_subset_of_card_le ?_ ?_⟩
  · intro t hm
    rw [on_oval hu,hb t hm,hb z hz]
  rw [D.oval_card _ hu]; exact ht

lemma locate {w : E → E} (he : 2*m+1 = q) (hm : 2 ≤ m)
    (hw : w ≠ 0) (hr : Rect.Relation q m w) (hn : (marks w).card < 4*m) :
    ∃ c u : E, u ≠ 0 ∧ oval q c u ⊆ marks w := by
  obtain ⟨σ,hσ⟩ := D.conj
  have hi (t : E) : σ (t^q) = t := by rw [hσ, D.twice]
  obtain ⟨T,hT,hc,hg⟩ := Rect.sparse σ hσ hi hm hw hr hn
  have ht : q < T.card := by omega
  obtain ⟨c,b,hb⟩ := Rect.norm_const σ hσ hi D.power.one_lt ht hg
  obtain ⟨u,hu,hd⟩ := D.contains_oval ht hb
  exact ⟨c,u,hu,hd ▸ hT⟩

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

/-- The signed, zero-diagonal character matrix. -/
def action (f : E → ℂ) (x : E) := ∑ y, (quadraticChar E (x-y) : ℂ) * f y

def Wave (q : ℕ) (e : ℤ) (f : E → ℂ) : Prop :=
  ∀ x, action f x = e * (q:ℂ) * f x

def vec (h : E → ℤ) (z : E) : ℂ := h z

def mode (q : ℕ) (c u t : E) : ℤ :=
  if t ∈ oval q c u then parity q ((t-c)/u) else 0

@[simp] lemma mode_mark (q : ℕ) (c u : E) :
    marks (mode q c u) = oval q c u := by
  ext t
  simp only [marked,mode]
  split
  · simp_all only [iff_true]; exact (pm _ _).ne
  · simp_all

lemma signed {t : E} (h : t ∈ oval q c u) : PM (mode q c u t) := by
  rw [mode, ite_eq_left h]
  exact pm _ _

lemma mode_at (c : E) (hu : u ≠ 0) (hz : z ∈ roots E q) :
    mode q c u (c+u*z) = parity q z := by
  rw [mode, ite_eq_left (param_mem c u hz), add_sub_cancel_left, mul_div_cancel_left₀ _ hu]

lemma mode_off {t : E} (h : t ∉ oval q c u) : mode q c u t = 0 :=
  ite_eq_right h

omit [Field E] [DecidableEq E] in
@[simp] lemma vec_marks (h : E → ℤ) : marks (vec h) = marks h := by
  ext; simp [vec]

lemma Wave.scale (h : Wave q e f) (a : ℂ) : Wave q e (fun t => a * f t) := by
  intro x
  have he : action (fun t => a*f t) x = a * action f x := by
    unfold action
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he,h x]; ring

lemma Wave.sub (h : Wave q e f) (hg : Wave q e g) :
    Wave q e (fun t => f t - g t) := by
  intro x
  simp only [action, mul_sub, sum_sub_distrib]
  rw [show ∑ y, (quadraticChar E (x-y) : ℂ) * f y = _ from h x,
    show ∑ y, (quadraticChar E (x-y) : ℂ) * g y = _ from hg x]

namespace OrderData

variable (D : OrderData E q)
include D

lemma total (f : E → ℂ) : ∑ x, action f x = 0 := by
  unfold action
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  have hh : ∑ x, quadraticChar E (x-y) = 0 :=
    ((Equiv.subRight y).sum_comp (quadraticChar E)).trans (quadraticChar_sum_zero D.odd_char)
  rw [← Finset.sum_mul, ← Int.cast_sum, hh, Int.cast_zero, zero_mul]

lemma perp (h : Wave q e f) (hg : Wave q d g) (hn : e ≠ d) :
    ∑ t, f t * g t = 0 := by
  have he : (e:ℂ)*q*(∑ t, f t*g t) = (d:ℂ)*q*(∑ t, f t*g t) := by
    calc
      _ = ∑ t, action f t * g t := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun t _ => by rw [h t];ring
      _ = ∑ t, f t * action g t := by
        simp only [action,Finset.sum_mul,Finset.mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [D.symm];ring
      _ = _ := by
        rw [Finset.mul_sum]; exact sum_congr rfl fun t _ => by rw [hg t,mul_left_comm]
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast D.power.one_lt.ne_zero
  exact (mul_eq_zero.mp (by rw [sub_mul];exact sub_eq_zero.mpr he :
    ((e:ℂ)*q - d*q)*(∑ t, f t*g t) = 0)).resolve_left
      (sub_ne_zero.mpr fun e' => hn (by exact_mod_cast mul_right_cancel₀ hq e'))


lemma wave_zero (he : PM e) (hf : Wave q e f) : ∑ t, f t = 0 := by
  have hv := D.total f
  rw [show action f = fun x => (e:ℂ)*q*f x from funext hf] at hv
  rw [← Finset.mul_sum] at hv
  have he' : (e : ℂ) ≠ 0 := by exact_mod_cast he.ne
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast D.power.one_lt.ne_zero
  exact (mul_eq_zero.mp hv).resolve_left (mul_ne_zero he' hq)

open scoped Classical

omit D in
lemma adjacency (f : E → ℂ) (x : E) :
    2 * ∑ y ∈ univ.filter (fun y => x ≠ y ∧ IsSquare (x-y)), f y =
      action f x + (∑ t, f t) - f x := by
  unfold action
  have hx : (∑ y, if x = y then f y else 0) = f x := by simp
  rw [sum_filter, Finset.mul_sum, ← hx, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  by_cases h : x = y
  · simp [h]
  by_cases hy : IsSquare (x-y)
  · simp [h, hy, (quadraticChar_one_iff_isSquare (sub_ne_zero.mpr h)).mpr hy]
    ring
  simp [h,hy,quadraticChar_neg_one_iff_not_isSquare.mpr hy]

lemma equivalence (he : PM e) :
    (∀ x, 2 * ∑ y ∈ univ.filter (fun y => x ≠ y ∧ IsSquare (x-y)), f y =
      ((e:ℂ) * q - 1) * f x) ↔ Wave q e f := by
  simp_rw [adjacency]
  constructor
  · intro h
    have ha (x : E) : action f x = (e:ℂ)*q*f x - ∑ t, f t := by
      linear_combination h x
    have hh := D.total f
    simp_rw [ha] at hh
    rw [sum_sub_distrib,← Finset.mul_sum, sum_const, nsmul_eq_mul,card_univ,D.size,
      Nat.cast_pow, ← sub_mul] at hh
    have hg := D.large
    have hne : (e:ℂ)*q - q^2 ≠ 0 := by
      have hz : e * (q:ℤ) - (q:ℤ)^2 ≠ 0 := by
        rcases he with rfl|rfl <;> nlinarith
      exact_mod_cast hz
    have hz := (mul_eq_zero.mp hh).resolve_left hne
    intro x; rw [ha,hz,sub_zero]
  intro h x
  rw [h x,D.wave_zero he h]
  ring

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

namespace OrderData

variable (D : OrderData E q)
include D

def turn (q : ℕ) (x z : E) := (x-z)^(q-1)*z

lemma turn_eval (x : E) (hz : z ∈ roots E q) :
    turn q x z * (x-z) = x^q*z - 1 := by
  unfold turn
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel D.power.one_lt.le, D.sub,sub_mul,
    ← pow_succ,root.mp hz]

lemma turn_inside (hx : x ∈ roots E q) (hz : z ∈ roots E q) (hn : x ≠ z) :
    turn q x z = -x⁻¹ := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hn)
  rw [D.turn_eval x hz, root_inv hx]
  field_simp [root_ne hx]
  ring

lemma turn_maps (hx : x ∉ roots E q) (hz : z ∈ roots E q) : turn q x z ∈ roots E q := by
  have hn : x ≠ z := fun he => hx (he.symm ▸ hz)
  rw [turn, root, mul_pow, root.mp (D.dir_mem (sub_ne_zero.mpr hn)), root.mp hz, one_mul]

lemma turn_inj (hx : x ∉ roots E q) :
    Set.InjOn (turn q x) ↑(roots E q) := by
  intro z hz w hw he
  have h₁ := D.turn_eval x hz
  have h₂ := D.turn_eval x hw
  rw [he] at h₁
  have ha : (x^(q+1)-1)*(z-w) = 0 := by
    rw [pow_succ]
    linear_combination (x-z)*h₂ - (x-w)*h₁
  exact sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (sub_ne_zero.mpr fun h => hx (root.mpr h)))

lemma turn_sign (u : E) (hz : z ∈ roots E q) (hn : x ≠ z) :
    quadraticChar E (u*(x-z)) * parity q z = quadraticChar E u * parity q (turn q x z) := by
  have hd := sub_ne_zero.mpr hn
  rw [map_mul,mul_assoc, D.chi hd, ← D.pm_mul (D.dir_mem hd) hz]
  rfl

lemma chord (hu : u ≠ 0) (hx : x ∈ roots E q) (hz : z ∈ roots E q) (hn : x ≠ z) :
    quadraticChar E (u*(x-z)) * parity q z = parity q (-(u^(q-1))) * parity q x := by
  have hi : x⁻¹ ∈ roots E q := by rw [root, inv_pow,root.mp hx, inv_one]
  rw [D.turn_sign u hz hn,D.turn_inside hx hz hn,D.sign_eq hu,
    ← neg_one_mul, D.pm_mul D.neg_root hi, D.pm_inv hx]
  ring


lemma evaluate (hu : u ≠ 0) (x c : E) :
    ∑ z ∈ roots E q, quadraticChar E (u*(x-z)) * parity q z =
      parity q (-(u^(q-1))) * q * mode q c u (c+u*x) := by
  by_cases hx : x ∈ roots E q
  · rw [mode_at c hu hx, ← add_sum_erase _ _ hx]
    simp only [sub_self,mul_zero,quadraticChar_zero,zero_mul,zero_add]
    rw [sum_congr rfl (g := fun _ => parity q (-(u^(q-1))) * parity q x)
      (fun z hz => D.chord hu hx (mem_erase.mp hz).2 (mem_erase.mp hz).1.symm),
      sum_const,card_erase_of_mem hx,D.count,Nat.add_sub_cancel,nsmul_eq_mul]
    ring
  have hne : c+u*x ∉ oval q c u := by
    rw [mem_oval hu,add_sub_cancel_left,mul_div_cancel_left₀ _ hu]
    exact hx
  have him : (roots E q).image (turn q x) = roots E q := by
    refine eq_of_subset_of_card_le ?_ (card_image_iff.mpr (D.turn_inj hx)).ge
    intro t ht
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact D.turn_maps hx hz
  have hsum : ∑ z ∈ roots E q, parity q (turn q x z) = 0 := by
    rw [← sum_image (f := parity q) (D.turn_inj hx),him,D.sum_zero]
  rw [mode_off hne,mul_zero]
  rw [sum_congr rfl (g := fun z => quadraticChar E u * parity q (turn q x z))
    (fun z hz => D.turn_sign u hz fun he => hx (he ▸ hz)), ← Finset.mul_sum,hsum,mul_zero]

lemma mode_wave (c : E) (hu : u ≠ 0) : Wave q (parity q (-(u^(q-1)))) (vec (mode q c u)) := by
  intro t
  let x := (t-c)/u
  have he : c+u*x = t := by unfold x; rw [mul_div_cancel₀ _ hu, add_sub_cancel]
  rw [← he,action]
  rw [← sum_subset (subset_univ (oval q c u)) (fun z _ hz => by simp [vec,mode_off hz])]
  unfold oval
  rw [sum_image (param_inj c hu).injOn]
  simp only [vec]
  norm_cast
  refine Eq.trans (sum_congr rfl ?_) (D.evaluate hu x c)
  intro z hz
  rw [mode_at c hu hz,show c+u*x-(c+u*z) = u*(x-z) by ring]

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

omit [Field E] [DecidableEq E] in
lemma scaled_marks {a : ℂ} (h : a ≠ 0) (f : E → ℂ) :
    marks (fun t => a*f t) = marks f := by
  ext; simp [h]

omit [Field E] in
lemma cancel_marks {a : ℂ} (h : a ≠ 0)
    (hc : ∀ t ∈ marks f ∩ marks g, f t = a*g t) :
    marks (fun t => f t - a*g t) = (marks f ∪ marks g) \ (marks f ∩ marks g) := by
  ext t
  by_cases ht : f t = 0
  · simp [ht,h]
  by_cases hu : g t = 0
  · simp [ht,hu]
  have he := hc t (by simp [ht,hu])
  simp [hu,he,h]

namespace OrderData
variable (D : OrderData E q)
include D

lemma unit_other : ∃ z ∈ roots E q, z ≠ 1 ∧ z ≠ -1 := by
  by_contra! h
  have hh : roots E q ⊆ {1,-1} := fun t ht => by
    simp only [mem_insert, mem_singleton]
    exact or_iff_not_imp_left.mpr (h t ht)
  have ha := (card_le_card hh).trans (card_insert_le _ _)
  rw [D.count, card_singleton] at ha
  have := D.large
  omega

lemma neg_mem (h : z ∈ roots E q) : -z ∈ roots E q := by
  rw [← neg_one_mul,root,mul_pow,root.mp D.neg_root,root.mp h,one_mul]

lemma cut_pair (hu : u ≠ 0) (hz : z ∈ roots E q) (h₁ : z ≠ 1) (h₂ : z ≠ -1) :
    oval q 0 u ∩ oval q (u+u*z) u = {u,u*z} := by
  have ho : (1:E) ∈ roots E q := by simp
  have hne : u ≠ u*z := fun h' => h₁ (mul_left_cancel₀ hu (h'.symm.trans (mul_one u).symm))
  have hle : {u,u*z} ⊆ oval q 0 u ∩ oval q (u+u*z) u := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_inter.mpr ⟨by simpa using param_mem 0 u ho,
        by simpa using param_mem (u+u*z) u (D.neg_mem hz)⟩
    exact mem_inter.mpr ⟨by simpa using param_mem 0 u hz,
      by simpa using param_mem (u+u*z) u D.neg_root⟩
  refine (eq_of_subset_of_card_le hle ?_).symm
  rw [card_pair hne]
  by_contra! h
  have he := (D.three hu hu h).1
  apply h₂
  apply mul_left_cancel₀ hu
  rw [mul_neg_one]
  linear_combination -he

lemma attain (he : PM e) :
    (∃ f : E → ℂ, Wave q e f ∧ (marks f).card = q+1) ∧
    (∃ f : E → ℂ, Wave q e f ∧ (marks f).card = 2*q-2) := by
  obtain ⟨u,hu,rfl⟩ := D.sign_exists he
  have hw := D.mode_wave 0 hu
  refine ⟨⟨_,hw,by rw [vec_marks,mode_mark,D.oval_card _ hu]⟩,?_⟩
  obtain ⟨z,hz,h₁,h₂⟩ := D.unit_other
  have hne : u ≠ u*z := fun h' => h₁ (mul_left_cancel₀ hu (h'.symm.trans (mul_one u).symm))
  let a := (parity q (-z) : ℂ)
  have ha : a ≠ 0 := by unfold a; exact_mod_cast (pm (-z) q).ne
  have hc := D.cut_pair hu hz h₁ h₂
  refine ⟨_,hw.sub ((D.mode_wave (u+u*z) hu).scale a),?_⟩
  rw [cancel_marks ha]
  · rw [vec_marks,vec_marks,mode_mark,mode_mark,card_sdiff_of_subset
      (inter_subset_left.trans subset_union_left)]
    have hd := card_union_add_card_inter (oval q 0 u) (oval q (u+u*z) u)
    rw [D.oval_card _ hu,D.oval_card _ hu,hc,card_pair hne] at hd
    rw [hc,card_pair hne]
    omega
  rw [vec_marks,vec_marks,mode_mark,mode_mark,hc]
  intro t ht
  simp only [mem_insert,mem_singleton] at ht
  unfold vec a
  norm_cast
  rcases ht with ht|ht <;> subst t
  · have h₃ : mode q 0 u u = 1 := by
      simpa [parity] using mode_at 0 hu (by simp : (1:E) ∈ roots E q)
    have h₄ := mode_at (u+u*z) hu (D.neg_mem hz)
    simp only [mul_neg,add_neg_cancel_right] at h₄
    rw [h₃,h₄,(pm _ _).sq]
  have h₃ : mode q 0 u (u*z) = parity q z := by simpa using mode_at 0 hu hz
  have h₄ : mode q (u+u*z) u (u*z) = parity q (-1:E) := by
    simpa using mode_at (u+u*z) hu D.neg_root
  rw [h₃,h₄,← neg_one_mul,D.pm_mul D.neg_root hz,mul_right_comm,(pm _ _).sq,one_mul]

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

omit [Field E] [Fintype E] [DecidableEq E] in
lemma aligned {T : Finset E} (g : E → ℂ) (hs : T.card ≤ q)
    (h : ∑ y ∈ T, g y = q) (hb : ∀ y ∈ T, ‖g y‖ ≤ 1) :
    T.card = q ∧ ∀ y ∈ T, g y = 1 := by
  have ha (y) (hy : y ∈ T) : (g y).re ≤ (1:ℝ) :=
    (Complex.re_le_norm _).trans (hb y hy)
  have ht : ∑ y ∈ T, (g y).re = (q:ℝ) := by rw [← Complex.re_sum,h];simp
  have hn : ∑ _y ∈ T, (1:ℝ) = (T.card:ℝ) := by simp
  have hc : T.card = q := by
    have hk := sum_le_sum ha
    rw [ht, hn] at hk
    exact le_antisymm hs (by exact_mod_cast hk)
  refine ⟨hc,fun y hy => ?_⟩
  have hr := (sum_eq_sum_iff_of_le ha).mp (by rw [ht,hn,hc]) y hy
  have hi := Complex.sq_norm (g y)
  rw [Complex.normSq_apply, hr] at hi
  have hu := hb y hy
  apply Complex.ext
  · exact hr
  rw [Complex.one_im]
  nlinarith [norm_nonneg (g y),sq_nonneg (g y).im]

lemma PM.norm {s : ℤ} (h : PM s) : ‖(s:ℂ)‖ = 1 := by
  rcases h with rfl | rfl <;> simp

def Pairs (e : ℤ) (f : E → ℂ) : Prop :=
  ∀ x ∈ marks f, ∀ y ∈ marks f, x ≠ y → (quadraticChar E (x-y):ℂ) * f y = e*f x

lemma row (he : PM e) (hf : Wave q e f) (hn : (marks f).card ≤ q+1)
    (hx : x ∈ marks f) (hm : ∀ y ∈ marks f, ‖f y‖ ≤ ‖f x‖) :
    (marks f).card = q+1 ∧ ∀ y ∈ marks f, x ≠ y →
      (quadraticChar E (x-y) : ℂ) * f y = e*f x := by
  let a := (e:ℂ)*f x
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast he.ne) ((marked _ _).mp hx)
  let g (y : E) := (quadraticChar E (x-y):ℂ) * f y / a
  have h : ∑ y ∈ (marks f).erase x, g y = q := by
    have hg : g x = 0 := by simp [g]
    have hrow := add_sum_erase (marks f) g hx
    rw [hg,zero_add] at hrow
    rw [hrow,sum_subset (subset_univ (marks f))
      (fun y _ hy => by simp [g,not_ne_iff.mp (mt (marked _ _).mpr hy)])]
    unfold g
    rw [← sum_div,div_eq_iff ha]
    change action f x = _
    rw [hf x]
    unfold a; ring
  have hb (y) (hy : y ∈ (marks f).erase x) : ‖g y‖ ≤ 1 := by
    have hs : PM (quadraticChar E (x-y)) :=
      quadraticChar_dichotomy (sub_ne_zero.mpr (mem_erase.mp hy).1.symm)
    unfold g
    rw [norm_div,norm_mul,hs.norm,one_mul]
    unfold a
    rw [norm_mul, he.norm, one_mul,div_le_one (norm_pos_iff.mpr ((marked _ _).mp hx))]
    exact hm y (mem_erase.mp hy).2
  have hsc := card_erase_add_one hx
  obtain ⟨h₁,h₂⟩ := aligned g (by omega) h hb
  refine ⟨by omega, fun y hy hne => ?_⟩
  exact (div_eq_one_iff_eq ha).mp (h₂ _ (mem_erase.mpr ⟨hne.symm,hy⟩))


lemma minimum (he : PM e) (hf : Wave q e f) (hw : f ≠ 0)
    (hn : (marks f).card ≤ q+1) : (marks f).card = q+1 ∧ Pairs e f := by
  obtain ⟨t,ht,hm⟩ := exists_max_image _ (fun z => ‖f z‖) (has_mark hw)
  obtain ⟨hc,hr⟩ := row he hf hn ht hm
  refine ⟨hc,fun x hx => (row he hf hn hx ?_).2⟩
  by_cases h : t = x
  · exact h ▸ hm
  have hc' : PM (quadraticChar E (t-x)) := quadraticChar_dichotomy (sub_ne_zero.mpr h)
  have hne := congrArg norm (hr x hx h)
  rw [norm_mul,norm_mul,hc'.norm,he.norm,one_mul,one_mul] at hne
  exact fun y hy => (hm y hy).trans_eq hne.symm

lemma Pairs.triple (h : Pairs e f) (he : PM e)
    (hx : x ∈ marks f) (hy : y ∈ marks f) (hz : z ∈ marks f)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    quadraticChar E (x-y) * quadraticChar E (y-z) * quadraticChar E (z-x) = e := by
  have ha : (e:ℂ)*e = 1 := by exact_mod_cast he.sq
  suffices
      (quadraticChar E (x-y):ℂ) * quadraticChar E (y-z) * quadraticChar E (z-x) = e by
    exact_mod_cast this
  apply mul_right_cancel₀ ((marked _ _).mp hx)
  rw [mul_assoc, h z hz x hx hzx, mul_left_comm, mul_assoc _ _ (f z),
    h y hy z hz hyz,mul_left_comm (quadraticChar E (x-y) : ℂ),
    h x hx y hy hxy,← mul_assoc,ha,one_mul]

lemma Pairs.proportional (h : Pairs e f) (hg : Pairs e g)
    (he : PM e) (hf : f ≠ 0) (hs : marks f = marks g) :
    ∃ b : ℂ, b ≠ 0 ∧ ∀ y, f y = b * g y := by
  obtain ⟨x,hx⟩ := has_mark hf
  have hx' : x ∈ marks g := hs ▸ hx
  refine ⟨f x/g x,div_ne_zero ((marked _ _).mp hx) ((marked _ _).mp hx'),fun y => ?_⟩
  by_cases hy : y ∈ marks f
  · by_cases hne : y = x
    · subst y; rw [div_mul_cancel₀ _ ((marked _ _).mp hx')]
    have hy' : y ∈ marks g := hs ▸ hy
    have hz : (e:ℂ) ≠ 0 := by exact_mod_cast he.ne
    apply mul_left_cancel₀ hz
    rw [← h y hy x hx hne,mul_left_comm,← hg y hy' x hx' hne,
      mul_left_comm,div_mul_cancel₀ _ ((marked _ _).mp hx')]
  have hy' : y ∉ marks g := hs ▸ hy
  simp only [marked,not_not] at hy hy'
  rw [hy,hy',mul_zero]


lemma Pairs.same (h : Pairs e f) (hg : Pairs d g) (he : PM e) (hd : PM d)
    (hn : 2 < (marks f).card) (hs : marks f = marks g) : e = d := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp hn
  exact (h.triple he hx hy hz hxy hyz hxz.symm).symm.trans
    (hg.triple hd (hs ▸ hx) (hs ▸ hy) (hs ▸ hz) hxy hyz hxz.symm)

lemma chi_inv (hx : x ≠ 0) : quadraticChar E (x⁻¹) = quadraticChar E x := by
  apply mul_right_cancel₀ (show PM (quadraticChar E x) from quadraticChar_dichotomy hx).ne
  rw [← map_mul,inv_mul_cancel₀ hx,map_one,← pow_two,quadraticChar_sq_one hx]

namespace OrderData

variable (D : OrderData E q)
include D

lemma inverse_pair (hp : Pairs e f) (he : PM e) (ht : z ∈ marks f)
    (hx : x ∈ (marks f).erase z) (hy : y ∈ (marks f).erase z) (hn : x ≠ y) :
    quadraticChar E ((x-z)⁻¹-(y-z)⁻¹) = e := by
  obtain ⟨hxz,hx'⟩ := mem_erase.mp hx
  obtain ⟨hyz,hy'⟩ := mem_erase.mp hy
  have ha := sub_ne_zero.mpr hxz
  have hb := sub_ne_zero.mpr hyz
  have hh : (x-z)⁻¹-(y-z)⁻¹ = (y-x)*(x-z)⁻¹*(y-z)⁻¹ := by
    field_simp
    ring
  rw [hh,map_mul,map_mul,chi_inv ha,chi_inv hb,D.symm y z]
  exact hp.triple he hy' hx' ht hn.symm hxz hyz.symm

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

namespace OrderData

variable (D : OrderData E q)
include D

open SquareSupport

/-- Work at the full size, where the approved paired-power theorem includes
the three-element case too. -/
lemma full {T : Finset E} (hc : T.card = q) (hz : 0 ∈ T) (ho : 1 ∈ T)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → IsSquare (x-y)) :
    ∀ t, t ∈ T ↔ t^q = t := by
  obtain ⟨p,n,hpr,_,hei⟩ := (isPrimePow_nat_iff _).mp D.power
  have : Fact p.Prime := ⟨hpr⟩
  have : CharP E p := by rw [← D.char_eq hpr hei.symm]; exact ringChar.charP E
  have hq := D.large
  have hd := D.half
  have hp' : Paired T q ((q+1)/2) := by
    intro x hx y hy
    change (x-y)^((q+1)/2) = (x^q-y^q)^((q+1)/2)
    rw [← D.sub, ← power_pair D.size D.power.one_lt (by decide : 0 < 2) (by omega) hd]
    by_cases h : x = y
    · exact ⟨0,by simp [h]⟩
    obtain ⟨z,hz'⟩ := IsSquare.exists_sq _ (hp x hx y hy h)
    exact ⟨_,hz'.symm⟩
  obtain ⟨B,hB,hP,hM⟩ := maximal_extension hp'
  have hn := card_le_card hB
  have hs := D.size
  rw [← hei] at hs hP hM
  rcases SquareSupport.large hs (hB hz) (hB ho) (by omega) (by omega) (by omega) hP hM (by omega) with
    ⟨hcard,hf⟩ | ⟨k,l,hk,hl,he,_,hcard,_⟩
  · rwa [eq_of_subset_of_card_le hB (by omega),← hei]
  have hlt : k*2 < n := by rw [he]; exact Nat.mul_lt_mul_of_pos_left (by omega) hk
  have ht := Nat.pow_lt_pow_right hpr.one_lt hlt
  rw [pow_mul] at ht
  omega

lemma line {T : Finset E} (hc : T.card = q) (hmiss : 0 ∉ T)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → quadraticChar E (x-y) = e) :
    ∃ a u : E, u ≠ 0 ∧ a^q*u - a*u^q ≠ 0 ∧ ∀ z ∈ T, z^q*u-z*u^q = a^q*u-a*u^q := by
  have hq := D.large
  obtain ⟨b,hb,a,ha,hba⟩ := one_lt_card.mp (by omega : 1 < T.card)
  let u := b-a
  have hu : u ≠ 0 := sub_ne_zero.mpr hba
  let r (z : E) := (z-a)/u
  have hr : Function.Injective r :=
    fun _ _ he => sub_left_inj.mp (div_left_inj₀ hu |>.mp he)
  have hS : ∀ t, t ∈ T.image r ↔ t^q = t := by
    refine D.full ((card_image_of_injective _ hr).trans hc)
      (mem_image.mpr ⟨a,ha,by simp [r]⟩) (mem_image.mpr ⟨b,hb,div_self hu⟩) ?_
    intro s hs t ht hne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    have hh : x ≠ y := fun h => hne (congrArg r h)
    rw [← quadraticChar_one_iff_isSquare (sub_ne_zero.mpr hne)]
    rw [show r x - r y = (x-y)*u⁻¹ by unfold r; rw [← sub_div, sub_sub_sub_cancel_right,div_eq_mul_inv],
      map_mul,chi_inv hu,hp x hx y hy hh,← hp b hb a ha hba]
    exact (show PM (quadraticChar E u) from quadraticChar_dichotomy hu).sq
  have eq (z : E) : r z ^ q = r z ↔ z^q*u-z*u^q = a^q*u-a*u^q := by
    rw [show r z = (z-a)/u by rfl, div_pow,D.sub,div_eq_div_iff (pow_ne_zero _ hu) hu]
    ring_nf
    constructor <;> intro h <;> linear_combination h
  refine ⟨a,u,hu,?_,fun z hz => (eq z).mp ((hS _).mp (mem_image_of_mem _ hz))⟩
  intro h
  have hi := (hS _).mpr ((eq 0).mpr (by simp [h,zero_pow D.power.one_lt.ne_zero]))
  obtain ⟨z,hz,he⟩ := mem_image.mp hi
  exact hmiss ((hr he) ▸ hz)


/-- A line of reciprocals, avoiding zero, gives a norm circle through the pole. -/
lemma undo_line {T : Finset E} (hmiss : 0 ∉ T) (hc : T.card = q)
    (hp : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → quadraticChar E (x-y) = e) :
    ∃ h : E, h ≠ 0 ∧ ∀ z ∈ T, (z⁻¹-h)^(q+1) = (-h)^(q+1) := by
  obtain ⟨a,u,hu,ha,he⟩ := D.line hc hmiss hp
  let b := a^q*u - a*u^q
  let h := -(u^q)/b
  have hb : b ≠ 0 := ha
  have hb' : b^q = -b := by
    unfold b
    rw [D.sub, mul_pow, mul_pow, D.twice, D.twice]
    ring
  have hh : h^q = u/b := by
    unfold h
    rw [div_pow,D.odd.neg_pow,D.twice,hb',neg_div_neg_eq]
  refine ⟨h,div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hu)) hb,fun z hz => ?_⟩
  have hn : z ≠ 0 := fun h => hmiss (h ▸ hz)
  have h₁ : z*h+z^q*h^q = 1 := by
    rw [hh]
    unfold h
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,div_eq_one_iff_eq hb]
    change z * -u^q + z^q * u = a^q*u - a*u^q
    linear_combination he z hz
  rw [pow_succ,pow_succ,D.sub,inv_pow,D.odd.neg_pow]
  field_simp
  linear_combination -h₁

lemma minimum_oval (he : PM e) (hf : Wave q e f) (hw : f ≠ 0)
    (hn : (marks f).card ≤ q+1) : ∃ c u : E, u ≠ 0 ∧ marks f = oval q c u := by
  obtain ⟨hc,hp⟩ := minimum he hf hw hn
  obtain ⟨t,ht⟩ := has_mark hw
  let R := fun z : E => (z-t)⁻¹
  have hr : Function.Injective R := fun _ _ h => sub_left_inj.mp (inv_injective h)
  let T := ((marks f).erase t).image R
  have ht' : 0 ∉ T := by
    intro h
    obtain ⟨z,hz,hz'⟩ := mem_image.mp h
    exact inv_ne_zero (sub_ne_zero.mpr (mem_erase.mp hz).1) hz'
  have hT : T.card = q := by
    unfold T
    rw [card_image_of_injective _ hr,card_erase_of_mem ht,hc]
    omega
  have hP : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → quadraticChar E (x-y) = e := by
    intro x hx y hy hn
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact D.inverse_pair hp he ht hv hw (fun h => hn (congrArg R h))
  obtain ⟨h,hh,h₁⟩ := D.undo_line ht' hT hP
  refine ⟨t+h,-h,neg_ne_zero.mpr hh,eq_of_subset_of_card_le ?_ ?_⟩
  · intro z hz
    rw [on_oval (neg_ne_zero.mpr hh),← sub_sub]
    by_cases hzt : z = t
    · simp [hzt]
    simpa [R] using h₁ (R z) (mem_image_of_mem R (mem_erase.mpr ⟨hzt,hz⟩))
  rw [D.oval_card _ (neg_ne_zero.mpr hh),hc]

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

section
variable {I : Type*} [Fintype I]

/-- Transfer *all* integer linear relations, even when individual coefficients
of a complex vector are not rational or its support shrinks in reduction. -/
def Transfer (f : I → ℂ) (w : I → E) : Prop :=
  ∀ r : I → ℤ, ∑ i, (r i:ℂ)*f i = 0 → ∑ i, (r i:E)*w i = 0

lemma reduce {f : I → ℂ} (hf : f ≠ 0) :
    ∃ w : I → E, w ≠ 0 ∧ Transfer f w := by
  classical
  let M := Submodule.span ℤ (Set.range f)
  let v (i : I) : M := ⟨f i,Submodule.subset_span (Set.mem_range_self i)⟩
  have : Module.Finite ℤ M := Module.Finite.span_of_finite ℤ (Set.finite_range f)
  let B := Module.Free.chooseBasis ℤ M
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hf
  have h : B.repr (v i) ≠ 0 := by
    intro he
    have ha : v i = 0 := B.repr.injective (he.trans (map_zero _).symm)
    exact hi (congrArg Subtype.val ha)
  obtain ⟨j,hj⟩ := Finsupp.ne_iff.mp h
  let φ := (Int.castAddHom E).toIntLinearMap.comp (B.coord j)
  refine ⟨fun i => φ (v i),?_,?_⟩
  · intro hz
    have hzero (a : ℂ) (ha : a ∈ M) : φ ⟨a,ha⟩ = 0 := by
      unfold M at ha
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨t,rfl⟩ := ha
        exact congrFun hz t
      | zero => exact map_zero φ
      | add a b ha hb ia ib =>
        change φ (⟨a,ha⟩ + ⟨b,hb⟩) = 0
        rw [map_add,ia,ib,add_zero]
      | smul c a ha ih =>
        change φ (c • (⟨a,ha⟩ : M)) = 0
        rw [map_smul,ih,smul_zero]
    have hv : φ (B j) = 0 := hzero _ (B j).property
    have hj' : φ (B j) = 1 := by
      change ((B.repr (B j) j : ℤ) : E) = 1
      simp
    exact one_ne_zero (hj'.symm.trans hv)
  intro r hr
  have hy : ∑ i, r i • v i = (0:M) := by
    apply Subtype.ext
    simpa [Submodule.coe_sum,v,zsmul_eq_mul] using hr
  have ha := congrArg φ hy
  simpa only [map_sum,map_smul,map_zero,zsmul_eq_mul] using ha

lemma Transfer.subset {f : I → ℂ} {w : I → E} (ht : Transfer f w) :
    marks w ⊆ marks f := by
  classical
  intro z hz
  rw [marked] at hz ⊢
  intro hf
  have hv := ht (fun i => if z = i then 1 else 0) (by simp [ite_mul,hf])
  exact hz (by simpa [ite_mul] using hv)

end


variable [Fintype E] [DecidableEq E] {q : ℕ} {f : E → ℂ} {e : ℤ} {u v w : E → E}

/-- Nullspace of the reduced character matrix. -/
def Null (w : E → E) := ∀ x, ∑ y, (quadraticChar E (x-y):E) * w y = 0

lemma Null.diff (h : Null w) (hg : Null v) (c : E) : Null (fun x => w x - c * v x) := by
  intro x
  simp only [mul_sub,sum_sub_distrib,h x]
  rw [show (∑ y, (quadraticChar E (x-y):E) * (c*v y)) =
       c * (∑ y, (quadraticChar E (x-y):E) * v y) from by
        rw [Finset.mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _,
      hg x, mul_zero, sub_zero]

lemma Transfer.kernel [CharP E q] (hf : Wave q e f) (ht : Transfer f w) : Null w := by
  intro x
  let r := fun y : E => quadraticChar E (x-y) - (if x = y then e*(q:ℤ) else 0)
  have he : ∑ i, (r i : ℂ) * f i = 0 := by
    simp only [r,Int.cast_sub,apply_ite (Int.cast (R := ℂ)),Int.cast_mul,Int.cast_natCast,
      Int.cast_zero,sub_mul,sum_sub_distrib,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]
    exact sub_eq_zero.mpr (hf x)
  simpa [r, CharP.cast_eq_zero E q] using ht r he

def red (h : E → ℤ) (z : E) : E := h z

omit [DecidableEq E] in
lemma integral (h : E → ℤ) : Transfer (vec h) (red h) := by
  intro r hr
  unfold vec at hr
  have hh : ∑ i, r i * h i = 0 := by exact_mod_cast hr
  unfold red
  exact_mod_cast congrArg (Int.cast (R := E)) hh

end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}

open Polynomial

lemma digit_pair {i j : ℕ} (hp : q.Prime) (hm : m < q) (hi : i ≤ m) (hj : j ≤ m) :
    ¬ q ∣ (m+q*m).choose (i+q*j) := by
  have : Fact q.Prime := ⟨hp⟩
  have hd {k : ℕ} (hk : k ≤ m) : ¬q ∣ m.choose k := by
    intro hf
    apply hm.not_ge
    rw [← hp.dvd_factorial, ← Nat.choose_mul_factorial_mul_factorial hk]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hf _) _
  have hh := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := m+q*m) (k := i+q*j) (p := q)
  rw [Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ hp.pos,Nat.add_mul_div_left _ _ hp.pos,
    Nat.mod_eq_of_lt hm,Nat.mod_eq_of_lt (hi.trans_lt hm),
    Nat.div_eq_of_lt hm,Nat.div_eq_of_lt (hi.trans_lt hm),zero_add,zero_add] at hh
  rw [hh.dvd_iff (dvd_refl q),hp.dvd_mul]
  exact not_or_intro (hd hi) (hd hj)

omit [DecidableEq E] in
/-- Extract any surviving binomial moment from a polynomial convolution. -/
lemma moment {w : E → E} {n i : ℕ} (hn : n < Fintype.card E)
    (h : ∀ x : E, ∑ y, (x-y)^n * w y = 0)
    (hi : i ≤ n) (hb : (n.choose i:E) ≠ 0) : ∑ y, w y * y^i = 0 := by
  let P (y : E) := C (w y) * (X + C (-y))^n
  have hz : ∑ y, P y = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id ?_ ?_
    · intro x
      rw [eval_finsetSum]
      simpa only [P,eval_mul,eval_pow,eval_add,eval_X,eval_C,id_eq,← sub_eq_add_neg,
        mul_comm] using h x
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) hn
    intro y _
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_pow,natDegree_X_add_C,mul_one])
  have he := congrArg (fun p : E[X] => p.coeff (n-i)) hz
  simp only [finsetSum_coeff, P,coeff_C_mul,coeff_X_add_C_pow,Nat.sub_sub_self hi,
    Nat.choose_symm hi,coeff_zero] at he
  apply mul_right_cancel₀ hb
  apply mul_right_cancel₀ (pow_ne_zero i (neg_ne_zero.mpr (one_ne_zero : (1:E) ≠ 0)))
  rw [zero_mul,zero_mul,Finset.sum_mul,Finset.sum_mul]
  refine Eq.trans (sum_congr rfl ?_) he
  intro y _
  rw [← neg_one_mul y,mul_pow]
  ring

namespace OrderData
variable (D : OrderData E q)
include D

lemma moments [CharP E q] {w : E → E} (hp : q.Prime) (he : 2*m+1 = q)
    (hw : Null w) : Rect.Relation q m w := by
  have ha : Fintype.card E / 2 = m + q*m := by
    rw [D.size]
    have h : q^2 = 2*(m+q*m)+1 := by nlinarith
    omega
  intro i hi j hj
  simp_rw [← pow_mul, ← pow_add]
  apply moment (n := m+q*m)
  · rw [← ha]; have := Fintype.card_pos (α := E);omega
  · intro x
    simpa only [quadraticChar_eq_pow_of_char_ne_two' D.odd_char,ha] using hw x
  · exact Nat.add_le_add hi (Nat.mul_le_mul_left q hj)
  exact mt (CharP.cast_eq_zero_iff E q _).mp (digit_pair hp (by omega) hi hj)

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

lemma PM.cast_ne {F : Type*} [Field F] (h : PM e) : (e:F) ≠ 0 := by
  rcases h with rfl|rfl <;> simp

@[simp] lemma red_marks (q : ℕ) (c u : E) :
    marks (red (mode q c u)) = oval q c u := by
  ext x
  rw [marked]
  by_cases h : x ∈ oval q c u
  · exact iff_of_true (signed h).cast_ne h
  simp [red,mode_off h,h]

namespace OrderData

variable (D : OrderData E q)
include D

/-- A support which cannot fit two different circles admits only a single
vector up to scale, provided every nonzero remainder contains a circle. -/
lemma single {F : Type*} [Field F] {P : (E → F) → Prop} {f g : E → F}
    (hu : u ≠ 0) (hs : marks g = oval q c u) (ht : marks g ⊆ marks f)
    (hn : (marks f).card < 2*q)
    (hc : ∀ a, P (fun t => f t - a*g t))
    (ha : ∀ w, w ≠ 0 → P w → marks w ⊆ marks f →
      ∃ c' u' : E, u' ≠ 0 ∧ oval q c' u' ⊆ marks w) :
    ∃ a : F, a ≠ 0 ∧ ∀ t, f t = a*g t := by
  obtain ⟨z,hz⟩ := (card_pos (s := marks g)).mp (by rw [hs,D.oval_card _ hu];omega)
  have hg := (marked _ _).mp hz
  let b := f z / g z
  let v (t : E) := f t - b*g t
  have hv : marks v ⊆ marks f := by
    intro t h
    by_contra ht'
    have h₁ := mt (@ht t) ht'
    rw [marked,not_not] at ht' h₁
    exact (marked _ _).mp h (by simp [v,ht',h₁])
  have he : v = 0 := by
    by_contra hne
    obtain ⟨c',u',hu',h⟩ := ha v hne (hc b) hv
    have hu₁ := D.unique hu hu' hn (hs ▸ ht) (h.trans hv)
    have hz' : z ∈ marks v := h ((hs.trans hu₁) ▸ hz)
    exact (marked _ _).mp hz' (sub_eq_zero.mpr (div_mul_cancel₀ _ hg).symm)
  exact ⟨b,div_ne_zero ((marked _ _).mp (ht hz)) hg,fun t => sub_eq_zero.mp (congrFun he t)⟩

lemma self_dot [CharP E q] (hu : u ≠ 0) (c : E) :
    ∑ z, red (mode q c u) z * red (mode q c u) z = 1 := by
  rw [← sum_subset (subset_univ (oval q c u)) (fun z _ hn => by simp [red,mode_off hn])]
  have h (z : E) (hz : z ∈ oval q c u) : red (mode q c u) z * red (mode q c u) z = 1 := by
    unfold red
    rcases signed hz with he | he <;> simp [he]
  rw [sum_congr rfl h,sum_const,D.oval_card _ hu,nsmul_eq_mul]
  simp

lemma reduced_span [CharP E q] {w : E → E} (hp : q.Prime)
    (hm : 2 ≤ m) (he : 2*m+1 = q) (hw : w ≠ 0) (hk : Null w)
    (hn : (marks w).card < 4*m) :
    ∃ c u : E, u ≠ 0 ∧ oval q c u ⊆ marks w ∧
      ∃ a : E, a ≠ 0 ∧ ∀ t, w t = a * red (mode q c u) t := by
  have ha (v : E → E) (hv : v ≠ 0) (hk' : Null v) (ht : marks v ⊆ marks w) :=
    D.locate he hm hv (D.moments hp he hk') ((card_le_card ht).trans_lt hn)
  obtain ⟨c,u,hu,ht⟩ := ha _ hw hk (Subset.rfl)
  have hg : Null (red (mode q c u)) :=
    Transfer.kernel (D.mode_wave c hu) (integral _)
  exact ⟨c,u,hu,ht,D.single hu (red_marks _ _ _) (by simpa using ht) (by omega)
    (hk.diff hg) ha⟩


/-- The lost complex sign is recovered by an integral row and a unit norm
modulo the characteristic. -/
lemma found [CharP E q] (hp : q.Prime) (hm : 2 ≤ m) (he : 2*m+1 = q)
    (hw : f ≠ 0) (hf : Wave q e f) (hn : (marks f).card < 4*m) :
    ∃ c u : E, u ≠ 0 ∧ oval q c u ⊆ marks f ∧ parity q (-(u^(q-1))) = e := by
  obtain ⟨w,hw',ht⟩ := reduce (E := E) hw
  obtain ⟨c,u,hu,hs,a,ha,heq⟩ :=
    D.reduced_span hp hm he hw' (ht.kernel hf) ((card_le_card ht.subset).trans_lt hn)
  refine ⟨c,u,hu,hs.trans ht.subset,?_⟩
  by_contra hne
  have hv := D.perp (D.mode_wave c hu) hf hne
  have hz : ∑ t, red (mode q c u) t * w t = 0 := ht _ hv
  apply ha
  calc
    a = a * (∑ z, red (mode q c u) z * red (mode q c u) z) := by rw [D.self_dot hu c,mul_one]
    _ = ∑ t, red (mode q c u) t * w t := by
      rw [Finset.mul_sum]
      exact sum_congr rfl fun t _ => by rw [heq t,mul_left_comm]
    _ = 0 := hz

lemma short_prime (hp : q.Prime) (hw : f ≠ 0) (hf : Wave q e f)
    (hn : (marks f).card < 2*q-2) (hs : q+1 < (marks f).card) : False := by
  have : CharP E q := by rw [← D.char_eq hp (pow_one q).symm]; exact ringChar.charP _
  obtain ⟨k,hk⟩ := D.odd
  have h₁ : 2 ≤ k := by omega
  have h₂ : 2*k+1 = q := hk.symm
  have h₃ : (marks f).card < 4*k := by omega
  obtain ⟨c,u,hu,ht,rfl⟩ := D.found hp h₁ h₂ hw hf h₃
  let g := vec (mode q c u)
  have hv : marks g = oval q c u := by simp [g]
  obtain ⟨b,hb,he⟩ := D.single (P := Wave q (parity q (-(u^(q-1)))))
    hu hv (by rw [hv];exact ht) (by omega) (fun a => hf.sub ((D.mode_wave c hu).scale a))
    (fun w hw' hp' ht' => by
      obtain ⟨a,v,ha,ha',_⟩ :=
        D.found hp h₁ h₂ hw' hp' ((card_le_card ht').trans_lt h₃)
      exact ⟨a,v,ha,ha'⟩)
  have he' : f = fun t => b*g t := funext he
  rw [he', scaled_marks hb, hv, D.oval_card c hu] at hs
  exact (lt_irrefl _ hs)

end OrderData
end PaleyModes
end

noncomputable section

namespace PaleyModes

open Finset

variable {E : Type*} [Field E]

variable [Fintype E] [DecidableEq E] {q m : ℕ} {x y z c u v : E}
variable {e d : ℤ} {f g : E → ℂ}

namespace OrderData

variable (D : OrderData E q)
include D

lemma classify (he : PM e) (hw : f ≠ 0) (hf : Wave q e f)
    (h : (marks f).card ≤ q+1 ∨ q.Prime ∧ (marks f).card < 2*q-2) :
    ∃ (c u : E) (b : ℂ), u ≠ 0 ∧ b ≠ 0 ∧ parity q (-(u^(q-1))) = e ∧
      ∀ x, f x = b * vec (mode q c u) x := by
  have hn : (marks f).card ≤ q+1 := by
    rcases h with h|⟨hp,hs⟩
    · exact h
    exact le_of_not_gt (D.short_prime hp hw hf hs)
  obtain ⟨c,u,hu,hc⟩ := D.minimum_oval he hf hw hn
  have hg : marks (vec (mode q c u)) = oval q c u := by simp
  have hq := D.large
  have ht : 2 < (marks f).card := by rw [hc,D.oval_card _ hu];omega
  have h₀ : vec (mode q c u) ≠ 0 := by
    intro hz
    rw [hc,← hg,hz] at ht
    simp [marks] at ht
  have hp := (minimum he hf hw hn).2
  have hd := (minimum (pm _ _) (D.mode_wave c hu) h₀
    (by rw [hg,D.oval_card _ hu])).2
  have he' := hp.same hd he (pm _ _) ht (hc.trans hg.symm)
  obtain ⟨b,hb,hh⟩ := hp.proportional (he'.symm ▸ hd) he hw (hc.trans hg.symm)
  exact ⟨c,u,b,hu,hb,he'.symm,hh⟩

end OrderData
end PaleyModes
end

open PaleyModes

theorem Conjectures.ArxivProblems.PaleySupportGap : (by
  classical
  exact ∀ q : ℕ, IsPrimePow q → Odd q →
    ∀ (E : Type*) [Field E] [Fintype E], Fintype.card E = q^2 →
    ∀ e : ℤ, e = 1 ∨ e = -1 →
    let s := fun f : E → ℂ => (Finset.univ.filter fun x => f x ≠ 0).card
    let A := fun (f : E → ℂ) (x : E) =>
      ∑ y ∈ Finset.univ.filter (fun y => x ≠ y ∧ IsSquare (x-y)), f y
    let H := fun f : E → ℂ => f ≠ 0 ∧ ∀ x, 2 * A f x = ((e:ℂ) * q - 1) * f x
    let ρ := fun z : E => if z^((q+1)/2) = 1 then (1:ℤ) else -1
    (∀ (f : E → ℂ), (H f ∧ (s f ≤ q+1 ∨ q.Prime ∧ s f < 2*q-2)) ↔
      ∃ (c u : E) (b : ℂ), u ≠ 0 ∧ b ≠ 0 ∧ ρ (-(u^(q-1))) = e ∧
        ∀ x, f x = if ((x-c)/u)^(q+1) = 1 then b * ρ ((x-c)/u) else 0) ∧
    (∃ f : E → ℂ, H f ∧ s f = q+1) ∧ (∃ f : E → ℂ, H f ∧ s f = 2*q-2)) := by
  classical
  intro q hp ho E _ _ hs e he s A H ρ
  have D : OrderData E q := ⟨hs,hp,ho⟩
  have hv (f : E → ℂ) : H f ↔ f ≠ 0 ∧ Wave q e f :=
    and_congr_right fun _ => D.equivalence he
  have hm (f : E → ℂ) : s f = (marks f).card := rfl
  have hsign : ρ = parity q := by ext; simp [ρ,parity]
  have hm' (c : E) {u : E} (hu : u ≠ 0) (b : ℂ) (x : E) :
      b * vec (mode q c u) x =
        if ((x-c)/u)^(q+1) = 1 then b * ρ ((x-c)/u) else 0 := by
    simp [hsign,vec,mode,mem_oval hu,mul_ite]
  have pos (f : E → ℂ) (h : 0 < (marks f).card) : f ≠ 0 := by
    rintro rfl
    simp [marks] at h
  refine ⟨fun f => ?_,?_⟩
  · rw [hv,hm]
    constructor
    · rintro ⟨⟨h₀,h₁⟩,hn⟩
      obtain ⟨c,u,b,hu,hb,hc,hh⟩ := D.classify he h₀ h₁ hn
      exact ⟨c,u,b,hu,hb,hsign ▸ hc,fun x => (hh x).trans (hm' c hu b x)⟩
    rintro ⟨c,u,b,hu,hb,hd,hh⟩
    rw [hsign] at hd
    have hff : f = fun x => b*vec (mode q c u) x :=
      funext fun x => (hh x).trans (hm' c hu b x).symm
    have hcard : (marks f).card = q+1 := by
      rw [hff,scaled_marks hb,vec_marks,mode_mark,D.oval_card _ hu]
    refine ⟨⟨pos f (by omega),?_⟩, Or.inl hcard.le⟩
    rw [hff,← hd]
    exact (D.mode_wave c hu).scale b
  obtain ⟨⟨f,hf,h₁⟩,⟨g,hg,h₂⟩⟩ := D.attain he
  have := D.large
  exact ⟨⟨f,(hv f).mpr ⟨pos f (by omega),hf⟩,(hm f).trans h₁⟩,
         ⟨g,(hv g).mpr ⟨pos g (by omega),hg⟩,(hm g).trans h₂⟩⟩
