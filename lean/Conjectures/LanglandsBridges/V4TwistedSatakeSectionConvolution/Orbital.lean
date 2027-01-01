import Mathlib
import Conjectures.LanglandsBridges.V4TwistedSatakeSectionConvolution.Descent

/- Orbital counts, the opposite-root identity and normalized spherical sums. -/

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY
open scoped Classical

variable {B E : Type} [Field B] [IsAlgClosed B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

structure Separates (w : Fin n → Lattice r) (D : Finset (Lattice r × Lattice r))
    (h e b : Lattice r) : Prop where
  pos : ∀ d ∈ D, 0 < pairing d.1 b ↔ 0 < pairing d.1 h
  regular : ∀ d ∈ D, pairing d.1 b ≠ 0
  roots : ∀ d ∈ D, ∀ d' ∈ D, pairing d.1 b = pairing d'.1 b →
    pairing d.1 h = pairing d'.1 h ∧ pairing d.1 e = pairing d'.1 e
  entries : ∀ i j i' j', grade w b i - grade w b j = grade w b i' - grade w b j' →
    grade w h i - grade w h j = grade w h i' - grade w h j' ∧
    grade w e i - grade w e j = grade w e i' - grade w e j'
  mixed : ∀ i j d, d ∈ D → grade w b i - grade w b j = pairing d.1 b →
    grade w h i - grade w h j = pairing d.1 h ∧ grade w e i - grade w e j = pairing d.1 e
  strict : ∀ i j i' j', grade w h i - grade w h j < grade w h i' - grade w h j' →
    grade w b i - grade w b j < grade w b i' - grade w b j'

lemma grade_diff (w : Fin n → Lattice r) (h : Lattice r) (i j : Fin n) :
    grade w h i - grade w h j = pairing (w i - w j) h :=
  (pairing_sub _ _ _).symm

/-- Refine the height order on a finite collection of lattice forms. -/
lemma height_refinement (T : Finset (Lattice r)) (h e : Lattice r) :
    ∃ L : ℤ, ∀ a ∈ T, ∀ c ∈ T, pairing a h < pairing c h →
      pairing a (L • h + e) < pairing c (L • h + e) := by
  let M := T.sup (fun a => (pairing a e).natAbs)
  let L : ℤ := 2 * (M : ℤ) + 1
  have bd (a) (ha : a ∈ T) : -(M : ℤ) ≤ pairing a e ∧ pairing a e ≤ (M : ℤ) := by
    have hm : (pairing a e).natAbs ≤ M :=
      Finset.le_sup (f := fun x => (pairing x e).natAbs) ha
    omega
  have hl : 0 ≤ L := by unfold L; omega
  refine ⟨L,?_⟩
  intro a ha c hc hac
  have h1 := mul_le_mul_of_nonneg_left (show pairing a h + 1 ≤ pairing c h by omega) hl
  rw [mul_add,mul_one] at h1
  have h2 := (bd a ha).2
  have h3 := (bd c hc).1
  rw [pair_right_add,pair_right_add,pair_right_smul,pair_right_smul]
  have heq : L = 2 * (M : ℤ) + 1 := rfl
  omega

lemma separate_weights (w : Fin n → Lattice r) (D : Finset (Lattice r × Lattice r))
    (h e : Lattice r) (σ : Equiv.Perm (Fin n))
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hf : StableDegree w σ h) (ef : StableDegree w σ e) :
    ∃ b, StableDegree w σ b ∧ Separates w D h e b := by
  let W := Finset.univ.image fun p : Fin n × Fin n => w p.1 - w p.2
  let T := insert (0 : Lattice r) (D.image Prod.fst ∪ W)
  have h0 : (0 : Lattice r) ∈ T := Finset.mem_insert_self _ _
  have hd (d) (h : d ∈ D) : d.1 ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨d,h,rfl⟩)))
  have hw (i j : Fin n) : w i - w j ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)))
  obtain ⟨L,hl⟩ := height_refinement T h e
  let b := L • h + e
  have hb (a : Lattice r) : pairing a b = L * pairing a h + pairing a e := by
    unfold b
    rw [pair_right_add,pair_right_smul]
  have eq (a) (ha : a ∈ T) (c) (hc : c ∈ T) (heq : pairing a b = pairing c b) :
      pairing a h = pairing c h ∧ pairing a e = pairing c e := by
    have ht : pairing a h = pairing c h := by
      rcases lt_trichotomy (pairing a h) (pairing c h) with hlt | h | hgt
      · exact False.elim ((hl a ha c hc hlt).ne heq)
      · exact h
      · exact False.elim ((hl c hc a ha hgt).ne heq.symm)
    rw [hb,hb,ht] at heq
    exact ⟨ht,add_left_cancel heq⟩
  have zero (a : Lattice r) : pairing 0 a = 0 := by simp [pairing]
  refine ⟨b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    unfold grade
    rw [hb,hb,show pairing (w (σ i)) h = _ from hf i,
      show pairing (w (σ i)) e = _ from ef i]
    rfl
  · intro d hm
    constructor
    · intro hp
      by_contra! hn
      have hn' := lt_of_le_of_ne hn (hr d hm)
      have hx : pairing d.1 b < pairing 0 b :=
        hl _ (hd d hm) _ h0 (by rw [zero]; exact hn')
      rw [zero] at hx
      exact hx.not_ge hp.le
    · intro hp
      have hx : pairing 0 b < pairing d.1 b :=
        hl _ h0 _ (hd d hm) (by rw [zero]; exact hp)
      rwa [zero] at hx
  · intro d hm heq
    have hh := (eq _ (hd d hm) _ h0 (heq.trans (zero b).symm)).1
    exact hr d hm (hh.trans (zero h))
  · intro d hm d' hm'
    exact eq _ (hd d hm) _ (hd d' hm')
  · intro i j k l
    simp only [grade_diff]
    exact eq _ (hw i j) _ (hw k l)
  · intro i j d hm
    simp only [grade_diff]
    exact eq _ (hw i j) _ (hd d hm)
  · intro i j k l
    simp only [grade_diff]
    exact hl _ (hw i j) _ (hw k l)

lemma model.high_separated (hG : model G w D) (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g) (ι : B →+* E)
    {h e b : Lattice r} (hb : Separates w D h e b)
    (x : (M E n)ˣ) (hx : ICv.good S x) :
    WN.High (grade w b) 1 (x.val-1) ↔ WN.High (grade w h) 1 (x.val-1) := by
  constructor
  · intro hh i j hij
    by_contra hn
    have hne : x.val - 1 ≠ 0 := fun h0 => hn (by rw [h0,Matrix.zero_apply])
    obtain ⟨a,c,hac,hmin⟩ := WN.minimum_weight (grade w b) hne
    have hpos : 0 < grade w b a - grade w b c :=
      lt_of_not_ge fun he => hac (hh a c (by omega))
    have hdiff : a ≠ c := by intro h; rw [h,sub_self] at hpos; omega
    rw [Matrix.sub_apply,Matrix.one_apply_ne hdiff,sub_zero] at hac
    obtain ⟨t,ht⟩ := hG.high_root S hS ι b hpos hx hmin rfl hac
    have hp := (hb.pos _ ht).mp ((grade_diff w b a c) ▸ hpos)
    change 0 < pairing (w a - w c) h at hp
    rw [← grade_diff] at hp
    exact hn (hmin i j (hb.strict i j a c (by omega)))
  · intro hh i j hij
    apply hh i j
    by_contra! hn
    have hlt := hb.strict i i i j (by rw [sub_self]; omega)
    rw [sub_self] at hlt
    omega

theorem model.separating_degree (hG : model G w D) (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g) (ι : B →+* E)
    (h e : Lattice r) (σ : Equiv.Perm (Fin n)) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hf : StableDegree w σ h) (ef : StableDegree w σ e) :
    ∃ b, StableDegree w σ b ∧ Separates w D h e b ∧
      ∀ x : (M E n)ˣ, ICv.good S x →
        (WN.High (grade w b) 1 (x.val-1) ↔ WN.High (grade w h) 1 (x.val-1)) := by
  obtain ⟨b,hs,hb⟩ := separate_weights w D h e σ hr hf ef
  exact ⟨b,hs,hb,hG.high_separated S hS ι hb⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {B E : Type} [Field B] [IsAlgClosed B] [Field E] {n r : ℕ}
    {G : Subgroup (M B n)ˣ} {w : Fin n → Lattice r}
    {D : Finset (Lattice r × Lattice r)}

lemma Separates.refine_pair {h e a c b : Lattice r}
    (hc : Separates w D h e c) (hb : Separates w D c a b) :
    Separates w D h e b ∧ Separates w D h a b := by
  have he : Separates w D h e b :=
    { pos := fun d hd => (hb.pos d hd).trans (hc.pos d hd)
      regular := hb.regular
      roots := fun d hd d' hd' hh => hc.roots d hd d' hd' (hb.roots d hd d' hd' hh).1
      entries := fun i j k l hh => hc.entries i j k l (hb.entries i j k l hh).1
      mixed := fun i j d hd hh => hc.mixed i j d hd (hb.mixed i j d hd hh).1
      strict := fun i j k l hlt => hb.strict i j k l (hc.strict i j k l hlt) }
  exact ⟨he,
    { pos := he.pos
      regular := he.regular
      roots := fun d hd d' hd' hh => ⟨(he.roots d hd d' hd' hh).1,(hb.roots d hd d' hd' hh).2⟩
      entries := fun i j k l hh => ⟨(he.entries i j k l hh).1,(hb.entries i j k l hh).2⟩
      mixed := fun i j d hd hh => ⟨(he.mixed i j d hd hh).1,(hb.mixed i j d hd hh).2⟩
      strict := he.strict }⟩

theorem model.separating_pair (hG : model G w D) (S : Set (MvPolynomial (Bi n) ℤ))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g) (ι : B →+* E)
    (h e a : Lattice r) (σ : Equiv.Perm (Fin n)) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (hf : StableDegree w σ h) (ef : StableDegree w σ e) (af : StableDegree w σ a) :
    ∃ b, StableDegree w σ b ∧ Separates w D h e b ∧ Separates w D h a b ∧
      ∀ x : (M E n)ˣ, ICv.good S x →
        (WN.High (grade w b) 1 (x.val-1) ↔ WN.High (grade w h) 1 (x.val-1)) := by
  obtain ⟨c,cf,hc,ec⟩ := hG.separating_degree S hS ι h e σ hr hf ef
  obtain ⟨b,bf,hb,eb⟩ := hG.separating_degree S hS ι c a σ hc.regular cf af
  obtain ⟨he,ha⟩ := hc.refine_pair hb
  exact ⟨b,bf,he,ha,fun x hx => (eb x hx).trans (ec x hx)⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Descent SatakeCount
variable {K E : Type} [Field K] [Field E] {n r : ℕ}
    {J : Type} [Fintype J] [DecidableEq J] {v : Fin n → ℤ} {m : ℤ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {b e a h : Lattice r}
    {H : Subgroup (M E n)ˣ}

lemma stage_act {x u : H} (hm : 0 < m) (hx : x ∈ stages H v 1)
    (hu : u ∈ stages H v m) : x*u ∈ stages H v 1 :=
  (level_mul (v:=v) (x:=x.val.val) (y:=u.val.val) (by decide : (0:ℤ)<1)
    hx (p_lower hu (by omega))).1

lemma stage_conj {x u : H} (hx : x ∈ stages H v 1) (hu : u ∈ stages H v m) :
    x⁻¹*u*x ∈ stages H v m ∧ piece v m (x⁻¹*u*x).val.val = piece v m u.val.val := by
  change High v 1 (x.val.val-1) at hx
  change High v m (u.val.val-1) at hu
  have hi := (level_inv (x:=x.val) (by decide) hx).1
  have eq : x.val.inv * u.val.val * x.val.val - 1 =
      (x.val.inv-1)*(u.val.val-1)*x.val.val + (u.val.val-1)*(x.val.val-1) + (u.val.val-1) := by
    simp only [sub_mul,one_mul,mul_sub,mul_one,x.val.inv_val]
    abel
  have h1 := (hi.mul hu).mul (level_high (by decide) hx)
  have h2 := hu.mul hx
  have ee (i j) (hij : v i - v j ≤ m) :
      (x.val.inv * u.val.val * x.val.val - 1) i j = (u.val.val-1) i j := by
    rw [eq,Matrix.add_apply,Matrix.add_apply,h1 i j (by omega),h2 i j (by omega),zero_add,zero_add]
  constructor
  · intro i j e
    exact (ee i j e.le).trans (hu i j e)
  change piece v m (x.val.inv * u.val.val * x.val.val) = _
  ext i j
  simp only [piece,Matrix.of_apply]
  split
  · next e =>
      have et := ee i j e.le
      simp only [Matrix.sub_apply,sub_left_inj] at et
      exact et
  · rfl

def shiftMap {G : Type} [Group G] (d x : G) : G := d⁻¹*x⁻¹*d*x

lemma shift_mem {d x : H}
    (hd : ∀ u ∈ stages H v 1, d⁻¹*u*d ∈ stages H v 1)
    (hx : x ∈ stages H v 1) : shiftMap d x ∈ stages H v 1 := by
  have hi : x⁻¹ ∈ stages H v 1 := (level_inv (x:=x.val) (by decide) hx).1
  exact stage_act (by decide) (hd _ hi) hx

namespace PlaceData
variable (L : PlaceData K E n) {P : Frame K J n} {d : L.H}

lemma shift_symbol (hv : ∀ i, v (L.σ i) = v i)
    (hp : P.Fixed L.σ L.f) (hP : Realizes P L.ρ L.S v m)
    (hs : Symbol L.C (stages L.H v m) (stages L.H v (m+1)) (L.read P v m)
      (integralVec L.F L.O J))
    (hd : ∀ u ∈ stages L.H v 1, d⁻¹*u*d ∈ stages L.H v 1)
    {c : L.F} (hc : ∀ u ∈ stages L.H v m, d⁻¹*u*d ∈ stages L.H v m ∧
      piece v m (d⁻¹*u*d).val.val = c.val • piece v m u.val.val) :
    ∀ x ∈ stages L.H v 1, ∀ u ∈ stages L.H v m,
      (shiftMap d x)⁻¹ * shiftMap d (x*u) ∈ stages L.H v m ∧
      L.read P v m ((shiftMap d x)⁻¹ * shiftMap d (x*u)) = (1-c) • L.read P v m u := by
  intro x hx u hu
  let y := shiftMap d x
  have hy := shift_mem hd hx
  have eq : y⁻¹ * shiftMap d (x*u) = (y⁻¹*(d⁻¹*u*d)*y)⁻¹*u := by
    dsimp only [y,shiftMap]
    group
  obtain ⟨hd',he'⟩ := hc u hu
  obtain ⟨hy',ey⟩ := stage_conj hy hd'
  obtain ⟨hz,ez⟩ := hs.sub _ hy' _ hu
  rw [eq]
  refine ⟨hz,?_⟩
  rw [ez,sub_smul,one_smul]
  congr 1
  apply L.lin_inj P
  rw [L.lin_smul,L.lin_read hp hP hv hy',L.lin_read hp hP hv hu,ey,he']

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Descent SatakeCount
variable {K E : Type} [Field K] [Field E] {n r : ℕ}
    {v : Fin n → ℤ} {m : ℤ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {b e a h : Lattice r}
    {H : Subgroup (M E n)ˣ} {F : Subfield E}

def upUnit (F : Subfield E) : Fˣ →* Eˣ := Units.map F.subtype.toMonoidHom
def element (F : Subfield E) (w : Fin n → Lattice r) (e : Lattice r) (t : Fˣ) :=
  diagUnit w e (upUnit F t)
def ratio (F : Subfield E) (t l : Fˣ) (c f : ℤ) : F := ((t^c * l^f)⁻¹ : Fˣ).val

lemma element_entry (F : Subfield E) (w : Fin n → Lattice r) (e : Lattice r)
    (t : Fˣ) (x : M E n) (i j) :
    ((element F w e t).inv * x * (element F w e t).val) i j =
      ((upUnit F t ^ (grade w e i - grade w e j))⁻¹ : Eˣ).val * x i j := by
  unfold element diagUnit
  dsimp only
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,inv_zpow,zpow_sub,
    mul_inv_rev,inv_inv,Units.val_mul]
  ring

lemma element_pair (F : Subfield E) (w : Fin n → Lattice r) (e a : Lattice r)
    (t l : Fˣ) (x : M E n) (i j) :
    let d := element F w e t * element F w a l
    (d.inv * x * d.val) i j =
      (ratio F t l (grade w e i - grade w e j) (grade w a i - grade w a j)).val * x i j := by
  change ((element F w a l).inv * (element F w e t).inv * x *
    ((element F w e t).val * (element F w a l).val)) i j = _
  rw [mul_assoc _ _ x,←mul_assoc _ _ (element F w a l).val,
    mul_assoc (element F w a l).inv,element_entry,element_entry,←mul_assoc,←Units.val_mul]
  congr 1
  change _ = (upUnit F ((t ^ (grade w e i - grade w e j) * l ^ (grade w a i - grade w a j))⁻¹)).val
  rw [map_inv,map_mul,map_zpow,map_zpow,mul_inv_rev]

lemma element_preserve {t l : Fˣ} {d : H} (hd : d.val = element F w e t * element F w a l) :
    ∀ u ∈ stages H v m, d⁻¹*u*d ∈ stages H v m := by
  intro u hu i j h
  change (d.val.inv*u.val.val*d.val.val-1) i j = 0
  have eq : d.val.inv*u.val.val*d.val.val-1 = d.val.inv*(u.val.val-1)*d.val.val := by
    rw [mul_sub,mul_one,sub_mul,d.val.inv_val]
  rw [eq,hd,element_pair,show (u.val.val-1) i j = 0 from hu _ _ h,mul_zero]

lemma element_scalar {t l : Fˣ} {d : H} (hd : d.val = element F w e t * element F w a l)
    (he : Separates w D h e b) (ha : Separates w D h a b) (z : HeightRoots D b m) :
    ∀ u ∈ stages H (grade w b) m, d⁻¹*u*d ∈ stages H (grade w b) m ∧
      piece (grade w b) m (d⁻¹*u*d).val.val =
        (ratio F t l (pairing z.val.1 e) (pairing z.val.1 a)).val •
          piece (grade w b) m u.val.val := by
  intro u hu
  refine ⟨element_preserve hd _ hu,?_⟩
  obtain ⟨hz,hzm⟩ := Finset.mem_filter.mp z.property
  ext i j
  change piece (grade w b) m (d.val.inv*u.val.val*d.val.val) i j = _
  simp only [piece,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  split
  · next hij =>
      have hh := hij.trans hzm.symm
      rw [hd,element_pair,(he.mixed i j z.val hz hh).2,(ha.mixed i j z.val hz hh).2]
  · rw [mul_zero]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY

variable {k : Type} [Field k] [IsAlgClosed k] {n r : ℕ} {G : Subgroup (M k n)ˣ}
    {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}

def discSum (D : Finset (Lattice r × Lattice r)) (h e a : Lattice r)
    (s : ℤ → ℤ → ℤ) : ℤ :=
  ∑ d ∈ D.filter (fun d => 0 < pairing d.1 h), s (pairing d.1 e) (pairing d.1 a)

def rootSum (D : Finset (Lattice r × Lattice r)) (h e : Lattice r) : ℤ :=
  ∑ d ∈ D.filter (fun d => 0 < pairing d.1 h), pairing d.1 e

lemma regular_image (h : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (A : Lattice r ≃ₗ[ℤ] Lattice r) (perm : ↥D ≃ ↥D)
    (hp : ∀ d e, pairing (perm d).val.1 (A e) = pairing d.val.1 e) :
    ∀ d ∈ D, pairing d.1 (A h) ≠ 0 := by
  intro d hd
  obtain ⟨c,hc⟩ := perm.surjective ⟨d,hd⟩
  have he := hp c h
  rw [hc] at he
  exact he.symm ▸ hr c.val c.property

/-- The two summands attached to opposite roots combine into the corrected
positive-root term, independently of the choice of positive system. -/
theorem model.full_discSum (hG : model G w D)
    (h e a : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (ha : ∀ d ∈ D, pairing d.1 a ≠ 0) (s : ℤ → ℤ → ℤ)
    (hs : ∀ c b, b ≠ 0 → s (-c) (-b) = s c b + c) :
    2 * discSum D h e a s + rootSum D h e =
      ∑ d ∈ D, s (pairing d.1 e) (pairing d.1 a) := by
  let f := fun d : Lattice r × Lattice r => s (pairing d.1 e) (pairing d.1 a)
  have hn : discSum D h e a s + rootSum D h e =
      ∑ d ∈ D.filter (fun d => ¬ 0 < pairing d.1 h), f d := by
    unfold discSum rootSum
    rw [←Finset.sum_add_distrib]
    refine Finset.sum_bij (fun d _ => -d) ?_ ?_ ?_ ?_
    · intro d hd
      obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hd
      refine Finset.mem_filter.mpr ⟨hG.neg_root (a := d.1) (b := d.2) hd,?_⟩
      change ¬ 0 < pairing (-d.1) h
      rw [pairing_left_neg]
      omega
    · intro d _ d' _ he
      exact neg_injective he
    · intro d hd
      obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hd
      have hne := hr d hd
      refine ⟨-d,Finset.mem_filter.mpr ⟨hG.neg_root (a := d.1) (b := d.2) hd,?_⟩,neg_neg d⟩
      change 0 < pairing (-d.1) h
      rw [pairing_left_neg]
      omega
    · intro d hd
      change _ = s (pairing (-d.1) e) (pairing (-d.1) a)
      rw [pairing_left_neg,pairing_left_neg,hs _ _ (ha d (Finset.mem_filter.mp hd).1)]
  rw [two_mul,add_assoc,hn]
  exact Finset.sum_filter_add_sum_filter_not D (fun d => 0 < pairing d.1 h) f

theorem model.double_discSum (hG : model G w D)
    (h e : Lattice r) (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (A : Lattice r ≃ₗ[ℤ] Lattice r) (perm : ↥D ≃ ↥D)
    (hp : ∀ d e, pairing (perm d).val.1 (A e) = pairing d.val.1 e)
    (s : ℤ → ℤ → ℤ) (hs : ∀ c b, b ≠ 0 → s (-c) (-b) = s c b + c) :
    2 * discSum D h e h s + rootSum D h e =
      2 * discSum D h (A e) (A h) s + rootSum D h (A e) := by
  rw [hG.full_discSum h e h hr hr s hs,
    hG.full_discSum h (A e) (A h) hr (regular_image h hr A perm hp) s hs]
  refine Finset.sum_bij (fun d hd => (perm ⟨d,hd⟩).val)
    (fun d hd => (perm ⟨d,hd⟩).property) ?_ ?_ ?_
  · intro d hd c hc he
    have he' : (⟨d,hd⟩ : ↥D) = ⟨c,hc⟩ := perm.injective (Subtype.ext he)
    exact congrArg Subtype.val he'
  · intro d hd
    obtain ⟨c,hc⟩ := perm.surjective ⟨d,hd⟩
    exact ⟨c.val,c.property,congrArg Subtype.val hc⟩
  · intro d hd
    rw [hp,hp]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData

variable {n r : ℕ} {w : Fin n → Lattice r} {D : Finset (Lattice r × Lattice r)}
    {h e a b : Lattice r} {m : ℤ}

def tailSum (D : Finset (Lattice r × Lattice r)) (b e a : Lattice r)
    (s : ℤ → ℤ → ℤ) (m : ℤ) : ℤ :=
  ∑ d ∈ D.filter (fun d => m ≤ pairing d.1 b), s (pairing d.1 e) (pairing d.1 a)

lemma tailSum.base (D : Finset (Lattice r × Lattice r)) (b e a : Lattice r)
    (s : ℤ → ℤ → ℤ) : ∃ N : ℤ, ∀ m ≥ N, tailSum D b e a s m = 0 := by
  let M := D.sup (fun d => (pairing d.1 b).natAbs)
  refine ⟨(M : ℤ) + 1,?_⟩
  intro m hm
  unfold tailSum
  apply Finset.sum_eq_zero
  intro d hd
  obtain ⟨hd,hp⟩ := Finset.mem_filter.mp hd
  have hb : (pairing d.1 b).natAbs ≤ M :=
    Finset.le_sup (f := fun d => (pairing d.1 b).natAbs) hd
  omega

lemma tailSum.one (he : Separates w D h e b) (a : Lattice r) (s : ℤ → ℤ → ℤ) :
    tailSum D b e a s 1 = discSum D h e a s := by
  have heq : D.filter (fun d => 1 ≤ pairing d.1 b) =
      D.filter (fun d => 0 < pairing d.1 h) := by
    ext d
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hd,hp⟩
      exact ⟨hd,(he.pos d hd).mp (by omega)⟩
    · rintro ⟨hd,hp⟩
      have ht := (he.pos d hd).mpr hp
      exact ⟨hd,by omega⟩
  unfold tailSum discSum
  rw [heq]

lemma tailSum.decompose (D : Finset (Lattice r × Lattice r)) (b e a : Lattice r)
    (s : ℤ → ℤ → ℤ) (m : ℤ) :
    tailSum D b e a s m =
      (∑ d ∈ D.filter (fun d => pairing d.1 b = m), s (pairing d.1 e) (pairing d.1 a)) +
      tailSum D b e a s (m+1) := by
  let C := D.filter (fun d => m ≤ pairing d.1 b)
  have h0 : C.filter (fun d => pairing d.1 b = m) =
      D.filter (fun d => pairing d.1 b = m) := by
    ext d
    simp only [C,Finset.mem_filter]
    exact ⟨fun hd => ⟨hd.1.1,hd.2⟩,fun hd => ⟨⟨hd.1,hd.2.ge⟩,hd.2⟩⟩
  have h1 : C.filter (fun d => ¬ pairing d.1 b = m) =
      D.filter (fun d => m+1 ≤ pairing d.1 b) := by
    ext d
    simp only [C,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hd,hp⟩,hne⟩
      exact ⟨hd,by omega⟩
    · rintro ⟨hd,hp⟩
      exact ⟨⟨hd,by omega⟩,by omega⟩
  have heq := Finset.sum_filter_add_sum_filter_not C (fun d => pairing d.1 b = m)
    (fun d => s (pairing d.1 e) (pairing d.1 a))
  rw [h0,h1] at heq
  exact heq.symm

lemma tailSum.step (he : Separates w D h e b) (ha : Separates w D h a b)
    (s : ℤ → ℤ → ℤ) (d : HeightRoots D b m) :
    tailSum D b e a s m =
      (Fintype.card (HeightRoots D b m) : ℤ) * s (pairing d.val.1 e) (pairing d.val.1 a) +
      tailSum D b e a s (m+1) := by
  rw [tailSum.decompose]
  apply congrArg (fun z => z + tailSum D b e a s (m+1))
  let C := D.filter (fun c => pairing c.1 b = m)
  calc
    _ = ∑ _c ∈ C, s (pairing d.val.1 e) (pairing d.val.1 a) := by
      apply Finset.sum_congr rfl
      intro c hc
      obtain ⟨hc,hcm⟩ := Finset.mem_filter.mp hc
      have eq := hcm.trans (height_eq d).symm
      rw [(he.roots c hc d.val (height_mem d) eq).2,
          (ha.roots c hc d.val (height_mem d) eq).2]
    _ = _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      change (C.card : ℤ) * _ = (Fintype.card ↥C : ℤ) * _
      rw [Fintype.card_coe]

lemma tailSum.empty (D : Finset (Lattice r × Lattice r)) (b e a : Lattice r)
    (s : ℤ → ℤ → ℤ) (m : ℤ) (he : IsEmpty (HeightRoots D b m)) :
    tailSum D b e a s m = tailSum D b e a s (m+1) := by
  rw [tailSum.decompose]
  have hz : D.filter (fun d => pairing d.1 b = m) = ∅ := by
    ext d
    exact ⟨fun hd => False.elim (he.false ⟨d,hd⟩),fun hd => False.elim (Finset.notMem_empty d hd)⟩
  rw [hz,Finset.sum_empty,zero_add]

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN Descent SatakeCount
variable {K E : Type} [Field K] [Field E] {n r : ℕ}
    {v : Fin n → ℤ} {m : ℤ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {b e a h : Lattice r}
    {H : Subgroup (M E n)ˣ} {F : Subfield E}

def WeightScale (F : Subfield E) (O : Subring E) (t l : Fˣ) (q : ℕ)
    (s : ℤ → ℤ → ℤ) : Prop :=
  ∀ (J : Type) [Fintype J] (c z : ℤ), z ≠ 0 →
    Scale (integralVec F O J) (fun v => (1 - ratio F t l c z) • v)
      ((q:ℝ) ^ ((Fintype.card J : ℤ) * s c z))

namespace PlaceData
variable (L : PlaceData K E n) {d : L.H} {t l : L.Fˣ} {q : ℕ} {s : ℤ → ℤ → ℤ}

theorem step_count (frame : Frames D b (grade w b) L.S L.σ L.f L.ρ)
    (hv : StableDegree w L.σ b) (he : Separates w D h e b) (ha : Separates w D h a b)
    (hr : ∀ z ∈ D, pairing z.1 a ≠ 0)
    (hd : d.val = element L.F w e t * element L.F w a l)
    (hq : 0 < q) (hs : WeightScale L.F L.O t l q s)
    (hm : 0 < m)
    (ih : Jacobian L.C (stages L.H (grade w b) 1) (stages L.H (grade w b) (m+1))
      (shiftMap d) ((q:ℝ) ^ tailSum D b e a s (m+1))) :
    Jacobian L.C (stages L.H (grade w b) 1) (stages L.H (grade w b) m)
      (shiftMap d) ((q:ℝ) ^ tailSum D b e a s m) := by
  classical
  obtain ⟨P,hp,hP⟩ := frame m hm
  have sy := L.symbol frame hv hm hp hP
  cases isEmpty_or_nonempty (HeightRoots D b m) with
  | inl h0 =>
    have eq : stages L.H (grade w b) (m+1) = stages L.H (grade w b) m := by
      ext u
      rw [sy.ker,and_iff_left (Subsingleton.elim _ _)]
    rw [tailSum.empty D b e a s m h0,←eq]
    exact ih
  | inr h1 =>
    obtain ⟨z⟩ := h1
    have hz := hr z.val (Finset.mem_filter.mp z.property).1
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq)
    rw [tailSum.step he ha s z,zpow_add₀ hq']
    exact Jacobian.symbol sy (fun _ hx _ hu => stage_act hm hx hu) (hs _ _ _ hz)
      (L.shift_symbol hv hp hP sy (element_preserve hd) (element_scalar hd he ha z)) ih

theorem count (frame : Frames D b (grade w b) L.S L.σ L.f L.ρ)
    (hv : StableDegree w L.σ b) (he : Separates w D h e b) (ha : Separates w D h a b)
    (hr : ∀ z ∈ D, pairing z.1 a ≠ 0)
    (hd : d.val = element L.F w e t * element L.F w a l)
    (hq : 0 < q) (hs : WeightScale L.F L.O t l q s) :
    Jacobian L.C (stages L.H (grade w b) 1) (stages L.H (grade w b) 1)
      (shiftMap d) ((q:ℝ) ^ discSum D h e a s) := by
  obtain ⟨N,hN⟩ := level_bound (grade w b)
  obtain ⟨Z,hZ⟩ := tailSum.base D b e a s
  have aux (k : ℕ) (m : ℤ) (hm : 0 < m) (hb : N ≤ m+k) (hz : Z ≤ m+k) :
      Jacobian L.C (stages L.H (grade w b) 1) (stages L.H (grade w b) m)
        (shiftMap d) ((q:ℝ) ^ tailSum D b e a s m) := by
    induction k generalizing m with
    | zero =>
      have eq : stages L.H (grade w b) m = {1} := by
        ext u
        constructor
        · intro hu
          exact Subtype.ext (level_trivial (x:=u.val) (v:=grade w b)
            (fun i j => (hN i j).trans_le (by omega : N ≤ m)) hu)
        intro hu
        rw [Set.mem_singleton_iff] at hu
        rw [hu]
        exact (level_one _ hm).1
      rw [eq,hZ m (by omega),zpow_zero]
      exact Jacobian.one _ _ _
    | succ k ih =>
      exact L.step_count frame hv he ha hr hd hq hs hm
        (ih (m+1) (by omega) (by omega) (by omega))
  rw [←tailSum.one he a s]
  exact aux (max N Z).toNat 1 (by decide) (by omega) (by omega)

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {E : Type} [Field E] {F : Subfield E} {O : Subring E} {t l u v : Fˣ} {q : ℕ}

def IntUnit (O : Subring E) {F : Subfield E} (u : Fˣ) : Prop :=
  u.val.val ∈ O ∧ u.inv.val ∈ O

lemma IntUnit.one (O : Subring E) (F : Subfield E) : IntUnit O (1 : Fˣ) :=
  ⟨O.one_mem,O.one_mem⟩

lemma IntUnit.mul (hu : IntUnit O u) (hv : IntUnit O v) : IntUnit O (u*v) :=
  ⟨O.mul_mem hu.1 hv.1,O.mul_mem hv.2 hu.2⟩

lemma IntUnit.inv (hu : IntUnit O u) : IntUnit O u⁻¹ := ⟨hu.2,hu.1⟩

lemma IntUnit.neg (hu : IntUnit O u) : IntUnit O (-u) := ⟨O.neg_mem hu.1,O.neg_mem hu.2⟩

lemma IntUnit.pow (hu : IntUnit O u) (n : ℕ) : IntUnit O (u^n) := by
  induction n with
  | zero => rw [pow_zero]; exact IntUnit.one O F
  | succ n ih => rw [pow_succ]; exact ih.mul hu

lemma IntUnit.zpow (hu : IntUnit O u) (k : ℤ) : IntUnit O (u^k) := by
  cases k with
  | ofNat n => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact hu.pow n
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,←Nat.cast_succ,zpow_natCast]
    exact (hu.pow _).inv

lemma unit_zpow_val (u : Fˣ) (k : ℤ) : (u ^ k).val = u.val ^ k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast,zpow_natCast,Units.val_pow_eq_pow_val]
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,zpow_neg,←Nat.cast_succ,zpow_natCast,zpow_natCast,
      Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]

lemma Digits.unit_power (hd : Digits F O t q) (ht : t.inv.val ∉ O)
    {k : ℤ} (hk : IntUnit O (t ^ k)) : k = 0 := by
  have aux (n : ℕ) : ¬ IntUnit O (t ^ (n+1)) := by
    intro hn
    have hpow : (t ^ n).val.val ∈ O := by
      rw [Units.val_pow_eq_pow_val]
      exact O.pow_mem hd.ht n
    have he : (t ^ (n+1))⁻¹ * t ^ n = t⁻¹ := by
      rw [pow_succ,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]
    have hh : ((t ^ (n+1))⁻¹ * t ^ n).val.val ∈ O := O.mul_mem hn.2 hpow
    rw [he] at hh
    exact ht hh
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at hk
    cases n with
    | zero => rfl
    | succ n => exact False.elim (aux n hk)
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,←Nat.cast_succ,zpow_natCast] at hk
    have hh := hk.inv
    rw [inv_inv] at hh
    exact False.elim (aux n hh)

lemma Digits.exponent_unique (hd : Digits F O t q) (ht : t.inv.val ∉ O)
    {k m : ℤ} (hu : IntUnit O u) (hv : IntUnit O v)
    (he : t.val^k * u.val = t.val^m * v.val) : k = m := by
  have he' : t^k * u = t^m * v := by
    apply Units.ext
    rw [Units.val_mul,Units.val_mul,unit_zpow_val,unit_zpow_val]
    exact he
  have eq : t ^ (k-m) = v * u⁻¹ := by
    calc
      t ^ (k-m) = (t^k * u) * (u⁻¹ * (t^m)⁻¹) := by
        rw [zpow_sub,mul_assoc (t^k),←mul_assoc u,mul_inv_cancel,one_mul]
      _ = (t^m * (t^m)⁻¹) * (v*u⁻¹) := by rw [he']; ac_rfl
      _ = _ := by rw [mul_inv_cancel,one_mul]
  exact sub_eq_zero.mp (hd.unit_power ht (eq.symm ▸ hv.mul hu.inv))

lemma Digits.one_sub_ratio (hd : Digits F O t q) (ht : t.inv.val ∉ O)
    (hl : IntUnit O l) (hi : ∀ z : ℤ, z ≠ 0 → l ^ z ≠ 1)
    (c z : ℤ) (hz : z ≠ 0) : 1 - ratio F t l c z ≠ 0 := by
  intro h
  have eq : (1 : Fˣ) = (t^c*l^z)⁻¹ := Units.ext (sub_eq_zero.mp h)
  have he := congrArg Inv.inv eq
  rw [inv_one,inv_inv] at he
  have he' : t^c = (l^z)⁻¹ := by
    calc
      t^c = t^c * l^z * (l^z)⁻¹ := by rw [mul_assoc,mul_inv_cancel,mul_one]
      _ = _ := by rw [←he,one_mul]
  have hc := hd.unit_power ht (show IntUnit O (t^c) by rw [he']; exact (hl.zpow z).inv)
  rw [hc,zpow_zero,one_mul] at he
  exact hi z hz he.symm

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {E : Type} [Field E] {F : Subfield E} {O : Subring E} {t l : Fˣ} {q : ℕ}

lemma ratio_flip (t l : Fˣ) (c z : ℤ) :
    1 - ratio F t l (-c) (-z) =
      -(t.val^c * (l^z).val) * (1 - ratio F t l c z) := by
  have ha : ratio F t l (-c) (-z) = (t^c * l^z).val := by
    unfold ratio
    rw [zpow_neg,zpow_neg,mul_inv_rev,inv_inv,inv_inv,mul_comm]
  have hb : (t^c * l^z).val * ratio F t l c z = 1 := (t^c * l^z).val_inv
  rw [ha,←unit_zpow_val,←Units.val_mul,neg_mul,mul_sub,mul_one,hb,neg_sub]

theorem Digits.factor (hd : Digits F O t q) (hq : 0 < q) (ht : t.inv.val ∉ O)
    (decomp : ∀ x : F, x ≠ 0 → ∃ k : ℤ, ∃ u : Fˣ, IntUnit O u ∧ x = t.val^k * u.val)
    (l : Fˣ) (hl : IntUnit O l) (hi : ∀ z : ℤ, z ≠ 0 → l ^ z ≠ 1) :
    ∃ s : ℤ → ℤ → ℤ, WeightScale F O t l q s ∧
      ∀ c z, z ≠ 0 → s (-c) (-z) = s c z + c := by
  have hex (c z : ℤ) : ∃ k : ℤ, z ≠ 0 →
      ∃ u : Fˣ, IntUnit O u ∧ 1 - ratio F t l c z = t.val^k * u.val := by
    by_cases hz : z = 0
    · exact ⟨0,fun hn => False.elim (hn hz)⟩
    obtain ⟨k,hk⟩ := decomp _ (hd.one_sub_ratio ht hl hi c z hz)
    exact ⟨k,fun _ => hk⟩
  choose s hs using hex
  refine ⟨s,?_,?_⟩
  · intro J _ c z hz
    obtain ⟨u,hu,he⟩ := hs c z hz
    exact hd.scale hq J _ _ ⟨u,hu.1,hu.2,he⟩
  · intro c z hz
    obtain ⟨u,hu,he⟩ := hs c z hz
    obtain ⟨v,hv,hv'⟩ := hs (-c) (-z) (neg_ne_zero.mpr hz)
    apply hd.exponent_unique ht hv ((hl.zpow z).neg.mul hu)
    change t.val ^ s (-c) (-z) * v.val = t.val ^ (s c z + c) * (-(l^z).val * u.val)
    rw [←hv',ratio_flip,he,zpow_add₀ t.ne_zero]
    ring

end SatakeData
end
end

section
noncomputable section
namespace SatakeCount
open Set DoubleCoset
variable {G I : Type} [Group G] {K : Subgroup G} {U : Set G} {T : I → G}

def trial (K : Subgroup G) (b d : G) (x : G) : Prop := d*x ∈ doubleCoset b K K
def orbital (K : Subgroup G) (b d : G) (x : G) : Prop := x⁻¹*d*x ∈ doubleCoset b K K

lemma dc_mul {b x : G} (hx : x ∈ doubleCoset b K K)
    {k l : G} (hk : k ∈ K) (hl : l ∈ K) : k*x*l ∈ doubleCoset b K K := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_doubleCoset.mp hx
  exact mem_doubleCoset.mpr ⟨k*u,K.mul_mem hk hu,v*l,K.mul_mem hv hl,by simp only [mul_assoc]⟩

lemma trial_invar (K : Subgroup G) (b d : G) : RightInvar K (trial K b d) := by
  intro x y hk hx
  have h := dc_mul (show d*x ∈ doubleCoset b K K from hx) K.one_mem hk
  simpa only [one_mul,mul_assoc,mul_inv_cancel_left,trial] using h

lemma orbital_invar (K : Subgroup G) (b d : G) : RightInvar K (orbital K b d) := by
  intro x y hk hx
  have h := dc_mul (show x⁻¹*d*x ∈ doubleCoset b K K from hx) (K.inv_mem hk) hk
  rw [show (x⁻¹*y)⁻¹*(x⁻¹*d*x)*(x⁻¹*y) = y⁻¹*d*y by group] at h
  exact h

structure Chart (K : Subgroup G) (U : Set G) (T : I → G) : Prop where
  cover : ∀ x : G, ∃ i, ∃ u ∈ U, cls K (T i * u) = cls K x
  uniq : ∀ i j, ∀ u ∈ U, ∀ v ∈ U, cls K (T i*u) = cls K (T j*v) →
    i = j ∧ cls K u = cls K v

namespace Chart

structure Coordinates (K : Subgroup G) (U : Set G) (T : I → G) where
  idx : G ⧸ K → I
  pos : G ⧸ K → G ⧸ K
  repr : ∀ c, ∃ u ∈ U, cls K (T (idx c)*u) = c ∧ pos c = cls K u

lemma coordinates (h : Chart K U T) : Nonempty (Coordinates K U T) := by
  have ha (c : G ⧸ K) : ∃ i, ∃ u ∈ U, cls K (T i*u) = c := by
    obtain ⟨x,rfl⟩ := QuotientGroup.mk_surjective c
    exact h.cover x
  choose i u hu he using ha
  exact ⟨⟨i,fun c => cls K (u c),fun c => ⟨u c,hu c,he c,rfl⟩⟩⟩

lemma read (h : Chart K U T) (C : Coordinates K U T)
    {i : I} {u : G} (hu : u ∈ U) :
    C.idx (cls K (T i*u)) = i ∧ C.pos (cls K (T i*u)) = cls K u := by
  obtain ⟨v,hv,he,hp⟩ := C.repr (cls K (T i*u))
  rw [hp]
  exact h.uniq _ i _ hv u hu he

def Reflected (T : I → G) (n : G) : Prop := ∀ i, ∃ j, n⁻¹ * (T i)⁻¹ * n = T j

lemma return_pos (h : Chart K U T) (C : Coordinates K U T)
    {n : G} (hn : Reflected T n) {x : G} (hx : x ∈ U) :
    C.pos (n⁻¹ • C.pos (n • cls K x)) = cls K x := by
  obtain ⟨u,hu,he,hp⟩ := C.repr (n • cls K x)
  let i := C.idx (n • cls K x)
  obtain ⟨j,hj⟩ := hn i
  have ee : n⁻¹ • cls K u = cls K (T j * x) := by
    rw [←hj]
    calc
      n⁻¹ • cls K u = (n⁻¹*(T i)⁻¹) • cls K (T i*u) := by
        change cls K (n⁻¹*u) = cls K (n⁻¹*(T i)⁻¹*(T i*u))
        congr 1
        group
      _ = cls K (n⁻¹*(T i)⁻¹*n*x) := by rw [show cls K (T i*u) = _ from he,←mul_smul]; rfl
  rw [hp,ee]
  exact (h.read C hx).2

lemma transfer (C : Coordinates K U T) {n d d' b : G}
    (hn : d' = n*d*n⁻¹) (hc : ∀ i, Commute d' (T i)) :
    MapsTo (fun c => C.pos (n • c)) (sections K U (orbital K b d))
      (sections K U (orbital K b d')) := by
  rintro _ ⟨x,hx,ho,rfl⟩
  obtain ⟨u,hu,he,hp⟩ := C.repr (n • cls K x)
  refine ⟨u,hu,?_,hp.symm⟩
  have ho' : orbital K b d' (n*x) := by
    rw [orbital,hn,show (n*x)⁻¹*(n*d*n⁻¹)*(n*x) = x⁻¹*d*x by group]
    exact ho
  let i := C.idx (n • cls K x)
  have hh := orbital_invar K b d' (n*x) (T i*u) (QuotientGroup.eq.mp he.symm) ho'
  simp only [orbital, mul_inv_rev, mul_assoc] at hh
  rw [←mul_assoc d',
    (hc i).eq] at hh
  simpa only [mul_assoc,inv_mul_cancel_left,orbital] using hh

theorem orbit_card (h : Chart K U T) {n d d' : G}
    (hn : Reflected T n) (hr : Reflected T n⁻¹)
    (hd : d' = n*d*n⁻¹) (hc : ∀ i, Commute d (T i)) (hc' : ∀ i, Commute d' (T i))
    (b : G) :
    (sections K U (orbital K b d)).ncard = (sections K U (orbital K b d')).ncard := by
  obtain ⟨C⟩ := h.coordinates
  have hh : d = n⁻¹*d'*(n⁻¹)⁻¹ := by rw [hd];group
  apply ncard_congr (fun c _ => C.pos (n • c)) (fun _ e => transfer C hd hc' e)
  · rintro _ _ ⟨x,hx,_,rfl⟩ ⟨y,hy,_,rfl⟩ e
    exact (h.return_pos C hn hx).symm.trans
      ((congrArg (fun z => C.pos (n⁻¹ • z)) e).trans (h.return_pos C hn hy))
  · rintro _ ⟨x,hx,ho,rfl⟩
    refine ⟨C.pos (n⁻¹ • cls K x), transfer C hh hc ⟨x,hx,ho,rfl⟩,?_⟩
    simpa only [inv_inv] using h.return_pos C hr hx

end Chart
end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set DoubleCoset SatakeData
open scoped Classical
variable {G I : Type} [Group G] {K : Subgroup G} {U : Set G} {T : I → G}
    {b d : G} {R : Finset G}

def RepData (K : Subgroup G) (b : G) (R : Finset G) : Prop :=
  (∀ a ∈ R, a ∈ doubleCoset b K K) ∧
    ∀ a : G, a ∈ doubleCoset b K K → ∃! y : ↥R, y.val⁻¹ * a ∈ K

lemma RepData.one (hr : RepData K b R) : InjOn (cls K) (↑R : Set G) := by
  intro x hx y hy e
  have hh := hr.2 y (hr.1 y hy)
  have ha : (⟨x,hx⟩ : ↥R) = ⟨y,hy⟩ :=
    hh.unique (QuotientGroup.eq.mp e) (by simp)
  exact congrArg Subtype.val ha

namespace Chart
variable (C : Coordinates K U T)

def box (C : Coordinates K U T) (R : Finset G) (i : I) :=
  R.filter fun x => C.idx (cls K x) = i

lemma trial_count (h : Chart K U T) (hr : RepData K b R) (i : I) :
    Mass (sections K U (trial K b (T i))) (box C R i).card := by
  let f : G → G ⧸ K := fun x => (T i)⁻¹ • cls K x
  have fi : InjOn f ↑(box C R i) := by
    intro x hx y hy e
    exact hr.one (Finset.mem_filter.mp hx).1 (Finset.mem_filter.mp hy).1
      (MulAction.injective (T i)⁻¹ e)
  have he : f '' ↑(box C R i) = sections K U (trial K b (T i)) := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨hx,hi⟩ := Finset.mem_filter.mp hx
      obtain ⟨u,hu,he,_⟩ := C.repr (cls K x)
      rw [hi] at he
      have ht : trial K b (T i) u := by
        have ha : trial K b 1 x := by rw [trial,one_mul];exact hr.1 x hx
        have he' := trial_invar K b 1 x (T i*u) (QuotientGroup.eq.mp he.symm) ha
        rwa [trial,one_mul] at he'
      refine ⟨u,hu,ht,?_⟩
      dsimp only [f]
      rw [←he,show cls K (T i*u) = T i • cls K u from rfl,inv_smul_smul]
    rintro ⟨u,hu,hb,rfl⟩
    obtain ⟨y,hy,_⟩ := hr.2 _ hb
    have he : cls K y.val = cls K (T i*u) := QuotientGroup.eq.mpr hy
    refine ⟨y.val,Finset.mem_filter.mpr ⟨y.property,?_⟩,?_⟩
    · rw [he];exact (h.read C hu).1
    dsimp only [f]
    rw [he,show cls K (T i*u) = T i • cls K u from rfl,inv_smul_smul]
  exact (Mass.by_image f fi he).mp ⟨Finset.finite_toSet _,by rw [ncard_coe_finset]⟩

lemma orbital_count (h : Chart K U T) (hr : RepData K b R) (i : I)
    (hd : d * (T i)⁻¹ ∈ K) (ho : (1:G) ∈ U)
    {r : ℝ} (hj : Jacobian K U U (shiftMap d) r) :
    Mass (sections K U (orbital K b d)) (r * (box C R i).card) := by
  have ee : trial K b d = trial K b (T i) := by
    funext x
    apply propext
    constructor
    · intro ht
      have hh := dc_mul (show d*x ∈ doubleCoset b K K from ht) (K.inv_mem hd) K.one_mem
      simpa only [trial,mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left,mul_one] using hh
    intro ht
    have hh := dc_mul (show T i*x ∈ doubleCoset b K K from ht) hd K.one_mem
    simpa only [trial,mul_assoc,inv_mul_cancel_left,mul_one] using hh
  have he : trial K b d ∘ shiftMap d = orbital K b d := by
    funext x
    rw [Function.comp_apply,trial,shiftMap,orbital,
      show d*(d⁻¹*x⁻¹*d*x) = x⁻¹*d*x by group]
  have ht := h.trial_count C hr i
  rw [←ee] at ht
  have hh := hj.global ho (by simp [shiftMap]) (trial_invar K b d)
    (by rw [he];exact orbital_invar K b d) ht.small
  rw [he,ht.card] at hh
  exact hh

end Chart
end SatakeCount
end
end

section
noncomputable section
namespace SatakeCount
open Set SatakeData
open scoped Classical
variable {G I : Type} [Group G] {K : Subgroup G} {U : Set G} {T : I → G}
    {b d : G} {R : Finset G}

namespace Chart

def Evaluates (K : Subgroup G) (U : Set G) (T : I → G) (f : G → ℂ) (v : I → ℂ) : Prop :=
  ∀ i, ∀ u ∈ U, ∀ a ∈ K, f (T i * u * a) = v i

lemma eval_idx (C : Coordinates K U T) {f : G → ℂ} {v : I → ℂ}
    (hf : Evaluates K U T f v) (x : G) : f x = v (C.idx (cls K x)) := by
  obtain ⟨u,hu,he,_⟩ := C.repr (cls K x)
  simpa only [mul_inv_cancel_left] using hf (C.idx (cls K x)) _ hu _ (QuotientGroup.eq.mp he)

theorem sum_eq (C : Coordinates K U T) {f g : G → ℂ} {v w : I → ℂ}
    (hf : Evaluates K U T f v) (hg : Evaluates K U T g w)
    (A : I ≃ I) (R : Finset G)
    (hc : ∀ i, ((box C R i).card : ℂ) * v i = ((box C R (A i)).card : ℂ) * w (A i)) :
    ∑ x ∈ R, f x = ∑ x ∈ R, g x := by
  let k (x : G) := C.idx (cls K x)
  let s := R.image k ∪ R.image (A.symm ∘ k)
  have h1 (x) (hx : x ∈ R) : k x ∈ s := Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)
  have h2 (x) (hx : x ∈ R) : (A.symm ∘ k) x ∈ s :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)
  rw [←Finset.sum_fiberwise_of_maps_to h1 f,←Finset.sum_fiberwise_of_maps_to h2 g]
  apply Finset.sum_congr rfl
  intro i _
  have es : R.filter (fun x => (A.symm ∘ k) x = i) = box C R (A i) := by
    ext x
    simp only [box,k,Function.comp_apply,Finset.mem_filter,A.symm_apply_eq]
  rw [es]
  change ∑ x ∈ box C R i, f x = _
  have e1 (j : I) (h : G → ℂ) (v' : I → ℂ) (hh : Evaluates K U T h v') :
      ∑ x ∈ box C R j, h x = ((box C R j).card : ℂ) * v' j := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    exact Finset.sum_congr rfl (fun x hx => (eval_idx C hh x).trans
      (congrArg v' (Finset.mem_filter.mp hx).2))
  rw [e1 i f v hf,e1 (A i) g w hg]
  exact hc i

end Chart

lemma normalized_mass {q : ℕ} (hq : 0 < q) {m n : ℕ}
    {e e' a a' : ℤ}
    (he : 2 * e + a = 2 * e' + a')
    (hm : (q:ℝ)^e * (m:ℝ) = (q:ℝ)^e' * (n:ℝ)) (z : ℂ) :
    (m:ℂ) * (z * (Real.sqrt (q:ℝ):ℂ) ^ (-a)) =
      (n:ℂ) * (z * (Real.sqrt (q:ℝ):ℂ) ^ (-a')) := by
  let Q : ℂ := Real.sqrt (q:ℝ)
  have hs : Q^ (2:ℤ) = (q:ℂ) := by
    change ((Real.sqrt (q:ℝ):ℂ) ^ (2:ℤ)) = _
    norm_cast
    exact Real.sq_sqrt (Nat.cast_nonneg _)
  have hn : Q ≠ 0 := by
    intro h
    rw [h,zero_zpow 2 (by decide : (2:ℤ) ≠ 0)] at hs
    exact (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hq) : (q:ℂ) ≠ 0) hs.symm
  have ht := congrArg Complex.ofReal hm
  simp only [Complex.ofReal_mul,Complex.ofReal_zpow,Complex.ofReal_natCast,←hs,←zpow_mul] at ht
  have back (b c : ℤ) (y : ℂ) :
      y * (z * Q^(-c)) = (Q^(2*b) * y) * (z * Q^(-(2*b+c))) := by
    calc
      _ = (Q^(2*b) * Q^(-(2*b+c))) * (y*z) := by
        rw [←zpow_add₀ hn,show 2*b + -(2*b+c) = -c by omega];ring
      _ = _ := by ring
  exact (back e a m).trans (by rw [ht,he,←back])

end SatakeCount
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {e a h : Lattice r}
    {H : Subgroup (M E n)ˣ} {F : Subfield E} {G : Subgroup (M B n)ˣ}

def Tri (v : Fin n → ℤ) (p : Fin n → E) (x : M E n) : Prop :=
  ∀ i j, v i ≤ v j → x i j = if i=j then p i else 0

lemma Tri.mul {v : Fin n → ℤ} {p p' : Fin n → E} {x y : M E n}
    (hx : Tri v p x) (hy : Tri v p' y) :
    Tri v (fun i => p i * p' i) (x*y) := by
  intro i j hij
  rw [Matrix.mul_apply,Finset.sum_eq_single i]
  · rw [hx i i le_rfl,hy i j hij,ite_eq_left rfl]
    split <;> simp
  · intro k _ hk
    by_cases he : v i ≤ v k
    · rw [hx i k he,ite_eq_right (Ne.symm hk),zero_mul]
    · have hn : k ≠ j := fun e => he (e.symm ▸ hij)
      rw [hy k j (by omega),ite_eq_right hn,mul_zero]
  · simp

lemma tri_stage {x : M E n} {v : Fin n → ℤ} :
    Tri v (fun _ => 1) x ↔ High v 1 (x-1) := by
  constructor
  · intro h i j hij
    rw [Matrix.sub_apply,h i j (by omega),Matrix.one_apply,sub_self]
  intro h i j hij
  have hh := h i j (by omega)
  rwa [Matrix.sub_apply,Matrix.one_apply,sub_eq_zero] at hh

lemma element_exp (t : Fˣ) (c : ℤ) : ((upUnit F t)^c).val = (t^c).val.val := by
  rw [←map_zpow]; rfl

lemma element_pow (t : Fˣ) (c : ℤ) : (t^c).val.val = t.val.val ^ c := by
  change F.subtype (t^c).val = _
  rw [unit_zpow_val,map_zpow₀];rfl

lemma element_tri (t : Fˣ) (w : Fin n → Lattice r) (e h : Lattice r) :
    Tri (grade w h) (fun i => (t ^ grade w e i).val.val) (element F w e t).val := by
  intro i j _
  change Matrix.diagonal (fun k => (upUnit F t ^ grade w e k).val) i j = _
  rw [Matrix.diagonal_apply,element_exp]

lemma element_inv_tri (t : Fˣ) (w : Fin n → Lattice r) (e h : Lattice r) :
    Tri (grade w h) (fun i => (t ^ (-grade w e i)).val.val) (element F w e t).inv := by
  intro i j _
  change Matrix.diagonal (fun k => ((upUnit F t)⁻¹ ^ grade w e k).val) i j = _
  rw [Matrix.diagonal_apply,inv_zpow,←zpow_neg,element_exp]

def TopShape (w : Fin n → Lattice r) (h : Lattice r) (t : E) (x : H) (e : Lattice r) :=
  Tri (grade w h) (fun i => t ^ grade w e i) x.val.val

lemma shape_iff {t : Fˣ} {d x : H} (hd : d.val = element F w e t) :
    TopShape w h t.val.val x e ↔ d⁻¹*x ∈ stages H (grade w h) 1 := by
  have ht : Tri (grade w h) (fun i => (t^grade w e i).val.val) d.val.val := by
    rw [hd]; exact element_tri _ _ _ _
  constructor
  · intro hx
    have hi : Tri (grade w h) (fun i => (t ^ (-grade w e i)).val.val) d.val.inv := by
      rw [hd];exact element_inv_tri _ _ _ _
    have hu := hi.mul hx
    have he : (fun i => (t ^ (-grade w e i)).val.val * t.val.val ^ grade w e i) =
        (fun _ => (1 : E)) := by
      funext i
      rw [element_pow,zpow_neg,inv_mul_cancel₀
        (zpow_ne_zero _ (show t.val.val ≠ 0 from (map_ne_zero F.subtype).mpr t.ne_zero))]
    rw [he] at hu
    exact tri_stage.mp hu
  intro hx
  have hu := ht.mul (tri_stage.mpr (show High (grade w h) 1 ((d⁻¹*x).val.val-1) from hx))
  change Tri _ (fun i => (t^grade w e i).val.val * 1) (d*(d⁻¹*x)).val.val at hu
  simp only [mul_inv_cancel_left,mul_one,element_pow] at hu
  exact hu

lemma model.grade_inj (hg : model G w D) (he : ∀ i, grade w e i = grade w a i) : e = a := by
  have aux (z : Lattice r) (c : Fin n → ℤ) :
      pairing (fun i => ∑ j, c j * w j i) z = ∑ j, c j * grade w z j := by
    simp only [grade,pairing,Finset.sum_mul,mul_assoc,Finset.mul_sum]
    rw [Finset.sum_comm]
  funext i
  obtain ⟨c,hc⟩ := hg.2.2.2.1 (Pi.single i 1)
  have eq : pairing (Pi.single i 1) e = pairing (Pi.single i 1) a := by
    rw [funext hc,aux,aux]
    exact Finset.sum_congr rfl fun j _ => congrArg ((c j) * ·) (he j)
  simpa [pairing,Pi.single_apply] using eq

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {e a h : Lattice r}
    {G : Subgroup (M B n)ˣ}

abbrev Index (w : Fin n → Lattice r) (σ : Equiv.Perm (Fin n)) := {e // StableDegree w σ e}

namespace PlaceData
variable (L : PlaceData K E n) {t : L.Fˣ}

def Diagonals (w : Fin n → Lattice r) : Prop :=
  ∀ e : Index w L.σ, ∀ t : L.Fˣ, element L.F w e.val t ∈ L.H

def torEl (hd : L.Diagonals w) (t : L.Fˣ) (e : Index w L.σ) : L.H :=
  ⟨element L.F w e.val t,hd e t⟩

lemma torEl_val (hd : L.Diagonals w) (t : L.Fˣ) (e : Index w L.σ) :
    (L.torEl hd t e).val = element L.F w e.val t := rfl

lemma diagonals [IsAlgClosed B] (hg : model G w D)
    (hS : ∀ g, g ∈ G ↔ ICv.good L.S g) (j : B →+* E) : L.Diagonals w := by
  intro e t
  refine (L.local_mem _).mpr ⟨hg.diagUnit_good _ hS j e.val (upUnit L.F t),?_,?_⟩
  · intro i k
    change Matrix.diagonal (fun u => (upUnit L.F t ^ grade w e.val u).val) i k ∈ L.A
    rw [Matrix.diagonal_apply,element_exp]
    split
    · exact ((L.fixed _).mp (t ^ grade w e.val i).val.property).1
    · exact L.A.zero_mem
  · apply Units.ext
    ext i k
    rw [twist_entry]
    change L.g (Matrix.diagonal (fun u => (upUnit L.F t ^ grade w e.val u).val)
      (L.σ.symm i) (L.σ.symm k)) = Matrix.diagonal (fun u => (upUnit L.F t ^ grade w e.val u).val) i k
    by_cases he : i = k
    · subst k
      rw [Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq,element_exp,
        ((L.fixed _).mp (t ^ grade w e.val (L.σ.symm i)).val.property).2,←e.property (L.σ.symm i),
        Equiv.apply_symm_apply]
      exact (element_exp _ _).symm
    rw [Matrix.diagonal_apply_ne _ (L.σ.symm.injective.ne he),
      Matrix.diagonal_apply_ne _ he,map_zero]

lemma compact_tor (hd : L.Diagonals w) (hu : IntUnit L.O t) (e : Index w L.σ) :
    L.torEl hd t e ∈ L.C := by
  apply (L.compact_mem _).mpr
  intro i j
  rw [L.torEl_val]
  change Matrix.diagonal (fun u => (upUnit L.F t ^ grade w e.val u).val) i j ∈ L.O ∧
    Matrix.diagonal (fun u => ((upUnit L.F t)⁻¹ ^ grade w e.val u).val) i j ∈ L.O
  rw [Matrix.diagonal_apply,Matrix.diagonal_apply,inv_zpow,←zpow_neg,element_exp,element_exp]
  split
  · exact ⟨(hu.zpow _).1,(hu.zpow _).1⟩
  exact ⟨L.O.zero_mem,L.O.zero_mem⟩

lemma stable_shape {x : L.H} (hd : Digits L.F L.O t q) (ht : t.inv.val ∉ L.O)
    (hx : TopShape w h t.val.val x e) : StableDegree w L.σ e := by
  intro i
  have dg (j) : x.val.val j j = (t ^ grade w e j).val.val := by
    rw [hx j j le_rfl,ite_eq_left rfl,element_pow]
  have hf := ((L.local_mem _).mp x.property).2.2
  have he := congrArg (fun b : (M E n)ˣ => b.val (L.σ i) (L.σ i)) hf
  change (twistMap L.σ L.g x.val).val (L.σ i) (L.σ i) = x.val.val (L.σ i) (L.σ i) at he
  rw [twist_entry,Equiv.symm_apply_apply,dg,dg,
    ((L.fixed _).mp (t ^ grade w e i).val.property).2] at he
  have ee : (t^grade w e (L.σ i)).val = (t^grade w e i).val := Subtype.ext he.symm
  rw [unit_zpow_val,unit_zpow_val] at ee
  exact hd.exponent_unique ht (IntUnit.one L.O L.F) (IntUnit.one L.O L.F)
    (by rw [ee])

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {e a h : Lattice r}
    {G : Subgroup (M B n)ˣ}

namespace PlaceData
variable (L : PlaceData K E n) {t : L.Fˣ}

lemma relative_diag (hd : L.Diagonals w) (t : L.Fˣ) (i j : Index w L.σ)
    {u v : L.H} (hu : u ∈ stages L.H (grade w h) 1) (hv : v ∈ stages L.H (grade w h) 1)
    (k : Fin n) :
    ((L.torEl hd t i*u)⁻¹ * (L.torEl hd t j*v)).val.val k k =
      (t^(grade w j.val k - grade w i.val k)).val.val := by
  have ui := (level_inv (v:=grade w h) (x:=u.val) (by decide : (0:ℤ)<1) hu).1
  have iv := tri_stage.mpr (show High (grade w h) 1 (v.val.val-1) from hv)
  have he := ((tri_stage.mpr ui).mul
    (element_inv_tri t w i.val h)).mul ((element_tri t w j.val h).mul iv)
  have hh := he k k le_rfl
  rw [ite_eq_left rfl] at hh
  rw [mul_inv_rev]
  change (u.val.inv * (element L.F w i.val t).inv *
    ((element L.F w j.val t).val * v.val.val)) k k = _
  simp only [one_mul,mul_one] at hh
  rw [hh,zpow_neg,zpow_sub,mul_comm (t^grade w j.val k)]
  rfl

lemma index_of_cls (hd : L.Diagonals w) (hg : model G w D)
    (ht : Digits L.F L.O t q) (ht' : t.inv.val ∉ L.O)
    (i j : Index w L.σ) {u v : L.H}
    (hu : u ∈ stages L.H (grade w h) 1) (hv : v ∈ stages L.H (grade w h) 1)
    (hc : cls L.C (L.torEl hd t i*u) = cls L.C (L.torEl hd t j*v)) : i = j := by
  apply Subtype.ext
  apply hg.grade_inj
  intro k
  have h1 := ((L.compact_mem _).mp (QuotientGroup.eq.mp hc) k k).1
  have h2 := ((L.compact_mem _).mp (QuotientGroup.eq.mp hc.symm) k k).1
  rw [L.relative_diag hd t i j hu hv] at h1
  rw [L.relative_diag hd t j i hv hu] at h2
  have hi : IntUnit L.O (t ^ (grade w i.val k - grade w j.val k)) := by
    refine ⟨h2,?_⟩
    change ((t ^ (grade w i.val k - grade w j.val k))⁻¹).val.val ∈ L.O
    rw [←zpow_neg,neg_sub]
    exact h1
  exact sub_eq_zero.mp (ht.unit_power ht' hi)

def Cover (w : Fin n → Lattice r) (h : Lattice r) (t : L.Fˣ) : Prop :=
  ∀ x : L.H, ∃ (b : L.H) (e : Lattice r), TopShape w h t.val.val b e ∧ ∃ k ∈ L.C, x = b*k

theorem chart (hd : L.Diagonals w) (hg : model G w D)
    (ht : Digits L.F L.O t q) (ht' : t.inv.val ∉ L.O) (hc : L.Cover w h t) :
    Chart L.C (stages L.H (grade w h) 1) (L.torEl hd t) := by
  constructor
  · intro x
    obtain ⟨b,e,hb,k,hk,rfl⟩ := hc x
    let i : Index w L.σ := ⟨e,L.stable_shape ht ht' hb⟩
    refine ⟨i,(L.torEl hd t i)⁻¹*b,(shape_iff (L.torEl_val hd t i)).mp hb,?_⟩
    rw [mul_inv_cancel_left]
    exact QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using hk :
      b⁻¹*(b*k) ∈ L.C)
  · intro i j u hu v hv he
    have hi := L.index_of_cls hd hg ht ht' i j hu hv he
    subst j
    refine ⟨rfl,?_⟩
    apply QuotientGroup.eq.mpr
    simpa only [mul_inv_rev,mul_assoc,inv_mul_cancel_left] using QuotientGroup.eq.mp he

def normSection (w : Fin n → Lattice r) (h : Lattice r) (t : L.Fˣ)
    (f : L.H → ℂ) (v : Lattice r → ℂ) : Prop :=
  ∀ x e, TopShape w h t.val.val x e → ∀ k ∈ L.C, f (x*k) = v e

lemma normalize (hd : L.Diagonals w) {f : L.H → ℂ} {v : Lattice r → ℂ}
    (hf : L.normSection w h t f v) :
    Chart.Evaluates L.C (stages L.H (grade w h) 1) (L.torEl hd t) f (fun i => v i.val) := by
  intro i u hu k hk
  refine hf _ _ ((shape_iff (L.torEl_val hd t i)).mpr ?_) k hk
  rw [inv_mul_cancel_left]
  exact hu

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount
variable {K B E : Type} [Field K] [Field B] [Field E] {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {e a h : Lattice r}
    {σ : Equiv.Perm (Fin n)} {G : Subgroup (M B n)ˣ}

def indexNeg (i : Index w σ) : Index w σ :=
  ⟨-i.val, by
    have e (k) : grade w (-i.val) k = -grade w i.val k := by
      simp only [grade,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
    intro k
    rw [e,e,i.property]⟩

def indexMap (A : Lattice r ≃ₗ[ℤ] Lattice r)
    (ha : ∀ e, StableDegree w σ (A e) ↔ StableDegree w σ e) :
    Index w σ ≃ Index w σ where
  toFun := fun e => ⟨A e.val,(ha _).mpr e.property⟩
  invFun := fun e => ⟨A.symm e.val,(ha _).mp (by rw [A.apply_symm_apply]; exact e.property)⟩
  left_inv := fun e => Subtype.ext (A.symm_apply_apply e.val)
  right_inv := fun e => Subtype.ext (A.apply_symm_apply e.val)

namespace PlaceData
variable (L : PlaceData K E n) (hd : L.Diagonals w)
    {t l : L.Fˣ} {y : L.H} {A : Lattice r ≃ₗ[ℤ] Lattice r}

lemma torEl_neg (t : L.Fˣ) (i : Index w L.σ) :
    L.torEl hd t (indexNeg i) = (L.torEl hd t i)⁻¹ := by
  apply Subtype.ext
  apply Units.ext
  change Matrix.diagonal (fun k => (upUnit L.F t ^ grade w (-i.val) k).val) =
    Matrix.diagonal (fun k => ((upUnit L.F t)⁻¹ ^ grade w i.val k).val)
  simp only [grade,pairing,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,inv_zpow,zpow_neg]

lemma torEl_comm (t l : L.Fˣ) (i j : Index w L.σ) :
    Commute (L.torEl hd t i) (L.torEl hd l j) := by
  apply Subtype.ext
  apply Units.ext
  let f := fun k => (upUnit L.F t ^ grade w i.val k).val
  let g := fun k => (upUnit L.F l ^ grade w j.val k).val
  change Matrix.diagonal f * Matrix.diagonal g = Matrix.diagonal g * Matrix.diagonal f
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

lemma torEl_action (ha : ∀ e, StableDegree w L.σ (A e) ↔ StableDegree w L.σ e)
    (hy : ∀ e i j, y.val.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e)
    (t : L.Fˣ) (e : Index w L.σ) :
    y * L.torEl hd t e * y⁻¹ = L.torEl hd t (indexMap A ha e) := by
  apply (mul_inv_eq_iff_eq_mul).mpr
  apply Subtype.ext
  apply Units.ext
  ext i j
  change (y.val.val * Matrix.diagonal (fun k => (upUnit L.F t ^ grade w e.val k).val)) i j =
    (Matrix.diagonal (fun k => (upUnit L.F t ^ grade w (A e.val) k).val) * y.val.val) i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases he : y.val.val i j = 0
  · rw [he,mul_zero,zero_mul]
  rw [show grade w (A e.val) i = grade w e.val j from hy e.val i j he,mul_comm]

lemma torEl_reflect (ha : ∀ e, StableDegree w L.σ (A e) ↔ StableDegree w L.σ e)
    (hy : ∀ e i j, y.val.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e)
    (t : L.Fˣ) :
    Chart.Reflected (L.torEl hd t) y ∧ Chart.Reflected (L.torEl hd t) y⁻¹ := by
  constructor
  · intro i
    let j := (indexMap A ha).symm (indexNeg i)
    refine ⟨j,?_⟩
    have he := L.torEl_action hd ha hy t j
    rw [show indexMap A ha j = indexNeg i from (indexMap A ha).apply_symm_apply _,
      L.torEl_neg] at he
    rw [←he]
    group
  intro i
  refine ⟨indexMap A ha (indexNeg i),?_⟩
  rw [inv_inv,←L.torEl_neg]
  exact L.torEl_action hd ha hy t _

def shifted (t l : L.Fˣ) (e a : Index w L.σ) := L.torEl hd t e * L.torEl hd l a

lemma shifted_mem (hl : IntUnit L.O l) (e a : Index w L.σ) :
    L.shifted hd t l e a * (L.torEl hd t e)⁻¹ ∈ L.C := by
  rw [shifted,(L.torEl_comm hd t l e a).eq,mul_assoc,mul_inv_cancel,mul_one]
  exact L.compact_tor hd hl a

lemma shifted_comm (t l : L.Fˣ) (e a i : Index w L.σ) :
    Commute (L.shifted hd t l e a) (L.torEl hd t i) :=
  (L.torEl_comm hd t t e i).mul_left (L.torEl_comm hd l t a i)

lemma shifted_action (ha : ∀ e, StableDegree w L.σ (A e) ↔ StableDegree w L.σ e)
    (hy : ∀ e i j, y.val.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e)
    (t l : L.Fˣ) (e a : Index w L.σ) :
    L.shifted hd t l (indexMap A ha e) (indexMap A ha a) = y * L.shifted hd t l e a * y⁻¹ := by
  rw [shifted,shifted,←L.torEl_action hd ha hy t,←L.torEl_action hd ha hy l]
  group

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount
variable {K B E k : Type} [Field K] [Field B] [Field E] [Field k] [IsAlgClosed B]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ}

def weight (ι : k ≃+* ℂ) (q : ℕ) (D : Finset (Lattice r × Lattice r))
    (h : Lattice r) (z : Fin r → kˣ) (e : Lattice r) :=
  (∏ i, ι (z i).val ^ e i) * (Real.sqrt (q:ℝ):ℂ) ^ (-rootSum D h e)

lemma weight_chi (ι : k ≃+* ℂ) (q : ℕ) (D : Finset (Lattice r × Lattice r))
    (h : Lattice r) (z : Fin r → kˣ) (e : Lattice r) :
    weight ι q D h z e = ι (chi z e).val * (Real.sqrt (q:ℝ):ℂ) ^ (-rootSum D h e) := by
  unfold weight
  congr 1
  change _ = ι ((Units.coeHom k) (∏ i, z i ^ e i))
  rw [map_prod,map_prod]
  apply Finset.prod_congr rfl
  intro i _
  change ι (z i).val ^ e i = ι ((z i ^ e i).val)
  rw [Units.val_zpow_eq_zpow_val,map_zpow₀]

namespace PlaceData
variable (L : PlaceData K E n) {t l : L.Fˣ} {y : L.H} {A : Lattice r ≃ₗ[ℤ] Lattice r}
    {s : ℤ → ℤ → ℤ}

def AllFrames (w : Fin n → Lattice r) (D : Finset (Lattice r × Lattice r)) :=
  ∀ b, StableDegree w L.σ b → Frames D b (grade w b) L.S L.σ L.f L.ρ

theorem jac (hG : model G w D) (hS : ∀ g, g ∈ G ↔ ICv.good L.S g) (j : B →+* E)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w L.σ h)
    (hF : L.AllFrames w D) (hd : L.Diagonals w)
    (hq : 0 < q) (hs : WeightScale L.F L.O t l q s)
    (e a : Index w L.σ) (ha : ∀ z ∈ D, pairing z.1 a.val ≠ 0) :
    Jacobian L.C (stages L.H (grade w h) 1) (stages L.H (grade w h) 1)
      (shiftMap (L.shifted hd t l e a)) ((q:ℝ) ^ discSum D h e.val a.val s) := by
  obtain ⟨b,hb,he,ha',hu⟩ := hG.separating_pair _ hS j h e.val a.val L.σ hr hf e.property a.property
  have hh : stages L.H (grade w b) 1 = stages L.H (grade w h) 1 := by
    ext x
    exact hu _ ((L.local_mem _).mp x.property).1
  rw [←hh]
  exact L.count (d:=L.shifted hd t l e a) (hF b hb) hb he ha' ha rfl hq hs

theorem equality (hG : model G w D) (hS : ∀ g, g ∈ G ↔ ICv.good L.S g) (j : B →+* E)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0) (hf : StableDegree w L.σ h)
    (hF : L.AllFrames w D)
    (ht : Digits L.F L.O t q) (ht' : t.inv.val ∉ L.O) (hc : L.Cover w h t)
    (hl : IntUnit L.O l) (hq : 0 < q) (hs : WeightScale L.F L.O t l q s)
    (hs' : ∀ c b, b ≠ 0 → s (-c) (-b) = s c b + c)
    (ha : ∀ e, StableDegree w L.σ (A e) ↔ StableDegree w L.σ e)
    (hy : ∀ e i j, y.val.val i j ≠ 0 → pairing (w i) (A e) = pairing (w j) e)
    (perm : ↥D ≃ ↥D) (hp : ∀ d e, pairing (perm d).val.1 (A e) = pairing d.val.1 e)
    (ι : k ≃+* ℂ) {z z' : Fin r → kˣ} {φ ψ : L.H → ℂ}
    (hz : ∀ e, StableDegree w L.σ e → chi z' (A e) = chi z e)
    (hφ : L.normSection w h t φ (weight ι q D h z))
    (hψ : L.normSection w h t ψ (weight ι q D h z')) :
    ∀ b R, RepData L.C b R → ∑ x ∈ R, φ x = ∑ x ∈ R, ψ x := by
  classical
  intro b R hR
  have hd := L.diagonals hG hS j
  have chart := L.chart hd hG ht ht' hc
  obtain ⟨C⟩ := chart.coordinates
  let B' := indexMap A ha
  apply Chart.sum_eq C (L.normalize hd hφ) (L.normalize hd hψ) B' R
  intro i
  let a : Index w L.σ := ⟨h,hf⟩
  have hj := L.jac hG hS j hr hf hF hd hq hs i a hr
  have hj' := L.jac hG hS j hr hf hF hd hq hs (B' i) (B' a) (regular_image h hr A perm hp)
  have h1 : (1 : L.H) ∈ stages L.H (grade w h) 1 := (level_one _ (by decide : (0:ℤ)<1)).1
  have h0 := chart.orbital_count C hR i (L.shifted_mem hd hl i a) h1 hj
  have h0' := chart.orbital_count C hR (B' i) (L.shifted_mem hd hl (B' i) (B' a)) h1 hj'
  obtain ⟨hn,hn'⟩ := L.torEl_reflect hd ha hy t
  have he := chart.orbit_card hn hn' (L.shifted_action hd ha hy t l i a)
    (L.shifted_comm hd t l i a) (L.shifted_comm hd t l (B' i) (B' a)) b
  have hm := h0.card.symm.trans ((congrArg Nat.cast he).trans h0'.card)
  change _ * weight ι q D h z i.val = _ * weight ι q D h z' (A i.val)
  rw [weight_chi,weight_chi,hz _ i.property]
  exact normalized_mass hq (hG.double_discSum h i.val hr A perm hp s hs') hm _

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {E : Type} [Field E] {F : Subfield E} {O : Subring E} {t l : Fˣ} {q : ℕ}

/-- If one plus the parameter had finite order, the Frobenius powers of the
parameter would repeat. Their valuations separate all of these powers. -/
lemma Digits.one_plus_order (hd : Digits F O t q) (ht : t.inv.val ∉ O)
    (p : ℕ) [Fact p.Prime] [CharP F p] (hl : l.val = 1 + t.val) :
    ∀ z : ℤ, z ≠ 0 → l ^ z ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hf (n : ℕ) : (l ^ (p ^ n)).val = 1 + t.val ^ (p ^ n) := by
    rw [Units.val_pow_eq_pow_val,hl]
    induction n with
    | zero => rw [pow_zero,pow_one,pow_one]
    | succ n ih =>
      rw [pow_succ,pow_mul,pow_mul,ih]
      change frobenius F p (1 + t.val ^ (p ^ n)) = 1 + frobenius F p (t.val ^ (p ^ n))
      rw [map_add,map_one]
  have mono : StrictMono (fun n : ℕ => p ^ n) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [pow_succ]
    exact lt_mul_of_one_lt_right (pow_pos hp.pos n) hp.one_lt
  have hn (N : ℕ) (hN : 0 < N) (he : l ^ N = 1) : False := by
    have rem (a : ℕ) : l ^ a = l ^ (a % N) := by
      conv_lhs => rw [←Nat.mod_add_div a N,pow_add,pow_mul,he,one_pow,mul_one]
    let r : Fin (N+1) → Fin N := fun i => ⟨p ^ i.val % N,Nat.mod_lt _ hN⟩
    have hi : Function.Injective r := by
      intro i j e
      have er : p ^ i.val % N = p ^ j.val % N := congrArg Fin.val e
      have ep : l ^ (p ^ i.val) = l ^ (p ^ j.val) := by
        rw [rem (p^i.val),rem (p^j.val),er]
      have ev := congrArg Units.val ep
      rw [hf,hf] at ev
      have et : (p ^ i.val : ℕ) = p ^ j.val := by
        have ez : ((p ^ i.val : ℕ) : ℤ) = ((p ^ j.val : ℕ) : ℤ) := by
          apply hd.exponent_unique ht (IntUnit.one O F) (IntUnit.one O F)
          rw [zpow_natCast,zpow_natCast,Units.val_one,mul_one,mul_one]
          exact add_left_cancel ev
        exact_mod_cast ez
      exact Fin.ext (mono.injective et)
    have hc := Fintype.card_le_of_injective r hi
    rw [Fintype.card_fin,Fintype.card_fin] at hc
    omega
  intro z hz he
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast,zpow_natCast] at he
    rw [Int.ofNat_eq_natCast] at hz
    exact hn n (by omega) he
  | negSucc n =>
    rw [Int.negSucc_eq,zpow_neg,←Nat.cast_succ,zpow_natCast] at he
    exact hn (n+1) (by omega) (inv_eq_one.mp he)

theorem Digits.perturb (hd : Digits F O t q) (ht : t.inv.val ∉ O)
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hunit : ∀ x : F, x.val ∈ O → x.val = 0 ∨ x.val⁻¹ ∉ O →
      ∃ y : F, y.val ∈ O ∧ x = t.val * y) :
    ∃ l : Fˣ, IntUnit O l ∧ ∀ z : ℤ, z ≠ 0 → l ^ z ≠ 1 := by
  have hnd : ¬ ∃ y : F, y.val ∈ O ∧ 1 + t.val = t.val * y := by
    rintro ⟨y,hy,he⟩
    have hm : t.val * (y-1) = 1 := by rw [mul_sub,←he,mul_one,add_sub_cancel_right]
    have hi : t.inv = y-1 := mul_left_cancel₀ t.ne_zero (t.val_inv.trans hm.symm)
    apply ht
    rw [hi]
    exact O.sub_mem hy O.one_mem
  have hm : (1 + t.val).val ∈ O := O.add_mem O.one_mem hd.ht
  have hne : 1 + t.val ≠ 0 := fun he =>
    hnd (hunit _ hm (Or.inl (congrArg Subtype.val he)))
  have hi : (1 + t.val).val⁻¹ ∈ O :=
    Classical.byContradiction fun hn => hnd (hunit _ hm (Or.inr hn))
  let l := Units.mk0 _ hne
  exact ⟨l,⟨hm,hi⟩,hd.one_plus_order ht p (l := l) rfl⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY LiuWeyl.WN SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}

namespace PlaceData
variable (P : PlaceData K E n) {t : P.Fˣ}

lemma lift_y (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hf : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    {y : (M B n)ˣ} (hy : y ∈ G) (ht : twistMap P.σ f y = y) :
    ICv.mp j y ∈ P.H := by
  have hh := twist_const α P.σ f hq hf ht
  refine (P.local_mem _).mpr ⟨ICv.go j ((hS y).mp hy),?_,?_⟩
  · intro i k
    obtain ⟨z,hz⟩ := hh i k
    change j (y.val i k) ∈ P.A
    rw [←hz,←RingHom.comp_apply,←hj]
    exact P.fieldLang.const _
  · apply Units.ext
    ext i k
    rw [twist_entry]
    change P.g (j (y.val (P.σ.symm i) (P.σ.symm k))) = j (y.val i k)
    have he : f (y.val (P.σ.symm i) (P.σ.symm k)) = y.val i k :=
      congrArg (fun x : (M B n)ˣ => x.val i k) ht
    obtain ⟨z,hz⟩ := hh (P.σ.symm i) (P.σ.symm k)
    have hc := P.const z
    rw [hj,RingHom.comp_apply,RingHom.comp_apply,hf',map_pow] at hc
    rw [←he,←hz,hf]
    exact hc

theorem local_sum (p : ℕ) [Fact p.Prime] [CharP B p] [CharP P.F p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hS : ∀ g, g ∈ G ↔ ICv.good P.S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (γ : Γ) (hσ : P.σ = σ γ)
    (hp : ∀ δ i j, pairing (w (σ δ i)) (u (τ δ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ γ i) = grade w h i)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ γ i) (σ γ j) = x.val i j)
    (hsL : ∀ δ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ δ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    (α : K →+* B) (j : B →+* E) (hj : P.ρ = j.comp α)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q) (hf' : ∀ z, P.f z = z^q)
    (ht : Digits P.F P.O t q) (ht' : t.inv.val ∉ P.O)
    (hu : ∀ x : P.F, x.val ∈ P.O → x.val = 0 ∨ x.val⁻¹ ∉ P.O →
      ∃ y : P.F, y.val ∈ P.O ∧ x = t.val*y)
    (dec : ∀ x : P.F, x ≠ 0 → ∃ i : ℤ, ∃ v : P.Fˣ, IntUnit P.O v ∧ x = t.val^i * v.val)
    (hc : P.Cover w h t) (ι : k ≃+* ℂ) {z z' : Fin r → kˣ} {φ ψ : P.H → ℂ}
    (hφ : P.normSection w h t φ (weight ι q D h z))
    (hψ : P.normSection w h t ψ (weight ι q D h z'))
    (he : ∃ b : L, tor u z' = b.val.val * tor u z * rot (τ γ) b.val.inv) :
    ∀ b R, RepData P.C b R → ∑ x ∈ R, φ x = ∑ x ∈ R, ψ x := by
  obtain ⟨y,hy,hyn,hyt,A,hA,hfA,hχ⟩ :=
    weyl_bridge hG hL hS h hr σ τ γ hp hf hsG hsL hpin he f hq hpw
  obtain ⟨perm,hp'⟩ := hG.root_permutation hy hyn hA
  rw [←hσ] at hyt hfA hχ hf hsG
  let Y : P.H := ⟨ICv.mp j y,P.lift_y hS α j hj f hq hpw hf' hy hyt⟩
  have hY (e i k) (hn : Y.val.val i k ≠ 0) : pairing (w i) (A e) = pairing (w k) e :=
    hA e i k (fun hz => hn (by change j (y.val i k) = 0;rw [hz,map_zero]))
  obtain ⟨l,hl,hi⟩ := ht.perturb ht' p hu
  have hpos : 0 < q := by omega
  obtain ⟨s,hs,hs'⟩ := ht.factor hpos ht' dec l hl hi
  have hF : P.AllFrames w D := by
    intro b hb
    rw [hj]
    exact hG.fixed_frames p hS α j b P.σ hb hsG P.f f hq hf' hpw
  exact P.equality hG hS j hr hf hF ht ht' hc hl hpos hs hs' hfA (y:=Y) hY perm hp' ι hχ hφ hψ

end PlaceData
end SatakeData
end
end

section
noncomputable section
namespace SatakeData

variable {D E : Type} [Field D] [Field E]

lemma residue_detect (v : ValuationSubring D) (O : ValuationSubring E) (ι : D →+* E)
    (hv : ∀ x : D, ι x ∈ O ↔ x ∈ v) (a b : v) :
    IsLocalRing.residue v a = IsLocalRing.residue v b ↔
      ι a.val - ι b.val ∈ O.nonunits := by
  have h (x : D) : ι x ∈ O.nonunits ↔ x ∈ v.nonunits := by
    rw [O.mem_nonunits_iff_or,v.mem_nonunits_iff_or,map_eq_zero_iff ι ι.injective,
      ←map_inv₀,hv]
  rw [←sub_eq_zero,←map_sub,IsLocalRing.residue_eq_zero_iff,
    ←ValuationSubring.coe_mem_nonunits_iff,←map_sub,h]
  rfl

theorem residue_reps (v : ValuationSubring D) [Finite (IsLocalRing.ResidueField v)]
    (O : ValuationSubring E) (ι : D →+* E) (hv : ∀ x : D, ι x ∈ O ↔ x ∈ v)
    (F : Subfield E) (inc : ∀ x, ι x ∈ F)
    (dense : ∀ x : F, ∃ y : D, x.val - ι y ∈ O ∧ (x.val - ι y = 0 ∨ (x.val - ι y)⁻¹ ∉ O)) :
    ∃ rep : Fin (Nat.card (IsLocalRing.ResidueField v)) → F, (∀ i, (rep i).val ∈ O) ∧
      ∀ u : F, u.val ∈ O → ∃! i, u.val - (rep i).val ∈ O.nonunits := by
  let e := (Finite.equivFin (IsLocalRing.ResidueField v)).symm
  choose d hd using fun i => IsLocalRing.residue_surjective (e i)
  let rep := fun i => (⟨ι (d i).val,inc _⟩ : F)
  refine ⟨rep,fun i => (hv _).mpr (d i).property,?_⟩
  intro u hu
  obtain ⟨y,hy,hn⟩ := dense u
  have hy' : y ∈ v := (hv y).mp (by
    have h := O.sub_mem hu hy
    rwa [sub_sub_cancel] at h)
  let a : v := ⟨y,hy'⟩
  have hn' : u.val - ι a.val ∈ O.nonunits := O.mem_nonunits_iff_or.mpr hn
  have hr (i) : u.val - (rep i).val ∈ O.nonunits ↔ IsLocalRing.residue v a = e i := by
    rw [←hd,residue_detect v O ι hv]
    constructor
    · intro hi
      have h := O.nonunits.sub_mem hi hn'
      rwa [sub_sub_sub_cancel_left] at h
    · intro hi
      have h := O.nonunits.add_mem hn' hi
      rwa [sub_add_sub_cancel] at h
  obtain ⟨i,hi⟩ := e.surjective (IsLocalRing.residue v a)
  exact ⟨i,(hr i).mpr hi.symm,fun j hj => e.injective (((hr j).mp hj).symm.trans hi.symm)⟩

theorem digits_of_residue (v : ValuationSubring D) [Finite (IsLocalRing.ResidueField v)]
    (O : ValuationSubring E) (ι : D →+* E) (hv : ∀ x : D, ι x ∈ O ↔ x ∈ v)
    (F : Subfield E) (inc : ∀ x, ι x ∈ F)
    (dense : ∀ x : F, ∃ y : D, x.val - ι y ∈ O ∧ (x.val - ι y = 0 ∨ (x.val - ι y)⁻¹ ∉ O))
    (t : Fˣ) (hu : ∀ x : F, (x.val ∈ O ∧ (x.val = 0 ∨ x.val⁻¹ ∉ O)) ↔
      ∃ y : F, y.val ∈ O ∧ x = t.val * y) :
    Digits F O.toSubring t (Nat.card (IsLocalRing.ResidueField v)) := by
  have shift (z : F) : (t.val*z).val ∈ O.nonunits ↔ z.val ∈ O := by
    constructor
    · intro hz
      obtain ⟨y,hy,eq⟩ := (hu _).mp
        ⟨ValuationSubring.nonunits_subset hz,O.mem_nonunits_iff_or.mp hz⟩
      rw [mul_left_cancel₀ t.ne_zero eq]
      exact hy
    · intro hz
      exact O.mem_nonunits_iff_or.mpr ((hu _).mpr ⟨z,hz,rfl⟩).2
  obtain ⟨r,hr,hr'⟩ := residue_reps v O ι hv F inc dense
  let rep := fun i => t.val⁻¹ * r i
  have et (i) : t.val * rep i = r i := by
    unfold rep
    rw [←mul_assoc,mul_inv_cancel₀ t.ne_zero,one_mul]
  refine ⟨((hu t.val).mpr ⟨1,O.one_mem,(mul_one _).symm⟩).1,rep,?_,?_⟩
  · intro i
    rw [et]
    exact hr i
  intro x hx
  have eq (i) : (x-rep i).val ∈ O ↔ (t.val*x).val - (r i).val ∈ O.nonunits := by
    rw [←shift,mul_sub,et]
    rfl
  obtain ⟨i,hi,hi'⟩ := hr' (t.val*x) hx
  exact ⟨i,(eq i).mpr hi,fun j hj => hi' j ((eq j).mp hj)⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {K E : Type} [Field K] [Field E]

lemma lang_coeff [IsAlgClosed K] (f : K →+* K) (q : ℕ) (hq : 1 < q)
    (hf : ∀ z, f z = z ^ q) (x : K) : ∃ y : K, y = x + f y := by
  have hn : ((Polynomial.X : Polynomial K) ^ q - Polynomial.X).natDegree ≠ 0 := by
    rw [Polynomial.natDegree_X_pow_sub_X hq]
    omega
  obtain ⟨y,he⟩ := IsAlgClosed.eval_surjective hn (-x)
  change Polynomial.eval y (Polynomial.X ^ q - Polynomial.X) = -x at he
  rw [Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,sub_eq_iff_eq_add] at he
  exact ⟨y,by rw [hf,he,←add_assoc,add_neg_cancel,zero_add]⟩

lemma lang_powerSeries [IsAlgClosed K] (f : K →+* K) (q : ℕ) (hq : 1 < q)
    (hf : ∀ z, f z = z ^ q) (x : PowerSeries K) :
    ∃ y : PowerSeries K, y = x + PowerSeries.map f y := by
  choose c hc using fun n => lang_coeff f q hq hf (PowerSeries.coeff n x)
  refine ⟨PowerSeries.mk c, PowerSeries.ext fun n => ?_⟩
  rw [map_add,PowerSeries.coeff_map,PowerSeries.coeff_mk]
  exact hc n

lemma clear_series (w : PowerSeries K →+* E) (hinj : Function.Injective w)
    (x : E) (hx : x ∈ Subfield.closure (Set.range w)) :
    ∃ m : ℕ, (w PowerSeries.X)^m * x ∈ w.range := by
  have hle : Subring.closure (Set.range w) ≤ w.range := Subring.closure_le.mpr (fun _ h => h)
  obtain ⟨a,ha,b,hb,rfl⟩ := Subfield.mem_closure_iff.mp hx
  obtain ⟨a,rfl⟩ := hle ha
  obtain ⟨b,rfl⟩ := hle hb
  by_cases hz : b = 0
  · refine ⟨0,?_⟩
    rw [hz,map_zero,div_zero,mul_zero]
    exact w.range.zero_mem
  have hb' : w b ≠ 0 := fun h => hz (hinj (h.trans (map_zero w).symm))
  refine ⟨b.order.toNat,a * PowerSeries.Inv_divided_by_X_pow_order hz,?_⟩
  symm
  rw [←mul_div_assoc,div_eq_iff hb',←map_pow,←map_mul,←map_mul]
  apply congrArg w
  calc
    _ = PowerSeries.X ^ b.order.toNat * a *
        (PowerSeries.Inv_divided_by_X_pow_order hz * PowerSeries.divXPowOrder b) := by
      rw [PowerSeries.Inv_divided_by_X_pow_order_leftInv,mul_one]
    _ = a * PowerSeries.Inv_divided_by_X_pow_order hz *
        (PowerSeries.X ^ b.order.toNat * PowerSeries.divXPowOrder b) := by ac_rfl
    _ = _ := by rw [PowerSeries.X_pow_order_mul_divXPowOrder]

theorem lang_ring [IsAlgClosed K] (w : PowerSeries K →+* E) (ρ : K →+* E)
    (g : E →+* E) (f : K →+* K) (q : ℕ) (hq : 1 < q)
    (hf : ∀ z, f z = z ^ q) (hw : ∀ a, w (PowerSeries.C a) = ρ a)
    (hg : ∀ z, g (w z) = w (PowerSeries.map f z)) (hinj : Function.Injective w) :
    RingData ρ g w.range ∧ RingData ρ g (Subfield.closure (Set.range w)).toSubring := by
  have hr : RingData ρ g w.range := by
    refine ⟨fun a => ⟨PowerSeries.C a,hw a⟩,?_,?_⟩
    · rintro _ ⟨z,rfl⟩
      exact ⟨PowerSeries.map f z,(hg z).symm⟩
    · rintro _ ⟨x,rfl⟩
      obtain ⟨y,he⟩ := lang_powerSeries f q hq hf x
      refine ⟨w y,⟨y,rfl⟩,?_⟩
      rw [hg,←map_add]
      exact congrArg w he
  let A := Subfield.closure (Set.range w)
  have sub : w.range ≤ A.toSubring := fun _ h => Subfield.subset_closure h
  have hX : w PowerSeries.X ≠ 0 :=
    fun h => PowerSeries.X_ne_zero (hinj (h.trans (map_zero w).symm))
  have hXm (m : ℕ) : (w PowerSeries.X)^m ∈ A :=
    A.pow_mem (sub ⟨PowerSeries.X,rfl⟩) _
  have hgX (m : ℕ) : g ((w PowerSeries.X)^m) = (w PowerSeries.X)^m := by
    rw [map_pow,hg,PowerSeries.map_X]
  refine ⟨hr,fun a => sub (hr.const a),?_,?_⟩
  · intro x hx
    obtain ⟨m,hm⟩ := clear_series w hinj x hx
    have hm' := hr.act _ hm
    rw [map_mul,hgX] at hm'
    have he := A.div_mem (sub hm') (hXm m)
    rwa [mul_div_cancel_left₀ _ (pow_ne_zero m hX)] at he
  · intro x hx
    obtain ⟨m,hm⟩ := clear_series w hinj x hx
    obtain ⟨y,hy,he⟩ := hr.lang _ hm
    refine ⟨y / (w PowerSeries.X)^m,A.div_mem (sub hy) (hXm m),?_⟩
    have hn := pow_ne_zero m hX
    apply mul_left_cancel₀ hn
    rw [map_div₀,hgX,mul_add,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]
    exact he

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {D E : Type} [Field D] [Field E] {F : Subfield E}

lemma near_unit (O : ValuationSubring E) (γ : D →+* F)
    (near : ∀ x : F, x ≠ 0 → ∃ y : D, (x.val - (γ y).val) / x.val ∈ O.nonunits)
    (x : F) (hx : x ≠ 0) :
    ∃ y : D, ∃ u : Fˣ, IntUnit O.toSubring u ∧ γ y = x * u.val := by
  obtain ⟨y,hy⟩ := near x hx
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  let a := γ y / x
  have he : 1 - a.val ∈ O.nonunits := by
    rw [sub_div,div_self hx'] at hy
    exact hy
  have hne : a.val ∉ O.nonunits := by
    intro ha
    have h := O.nonunits.add_mem he ha
    rw [sub_add_cancel,O.mem_nonunits_iff_or,inv_one] at h
    exact h.elim one_ne_zero (fun hn => hn O.one_mem)
  have hz : a ≠ 0 := fun h => hne (by rw [h]; exact O.nonunits.zero_mem)
  have hm : a.val ∈ O := by
    have h := O.sub_mem O.one_mem (ValuationSubring.nonunits_subset he)
    rwa [sub_sub_cancel] at h
  have hi : a.val⁻¹ ∈ O := Classical.byContradiction fun hn =>
    hne (O.mem_nonunits_iff_or.mpr (Or.inr hn))
  refine ⟨y,Units.mk0 a hz,⟨hm,hi⟩,?_⟩
  change γ y = x * (γ y / x)
  rw [mul_div_cancel₀ _ hx]

lemma near_uniformizer (v : ValuationSubring D) [IsDiscreteValuationRing v]
    (O : ValuationSubring E) (γ : D →+* F) (hv : ∀ y : D, (γ y).val ∈ O ↔ y ∈ v)
    (near : ∀ x : F, x ≠ 0 → ∃ y : D, (x.val - (γ y).val) / x.val ∈ O.nonunits)
    (t : Fˣ) (hu : ∀ x : F, (x.val ∈ O ∧ (x.val = 0 ∨ x.val⁻¹ ∉ O)) ↔
      ∃ y : F, y.val ∈ O ∧ x = t.val * y) :
    ∃ π : v, Irreducible π ∧ ∃ u : Fˣ, IntUnit O.toSubring u ∧
      γ π.val = t.val * u.val := by
  obtain ⟨a,u,hu',hea⟩ := near_unit O γ near t.val t.ne_zero
  have hm (z : D) : (γ z).val ∈ O.nonunits ↔ z ∈ v.nonunits := by
    have hz : (γ z).val = 0 ↔ z = 0 :=
      ⟨fun e => γ.injective ((show γ z = 0 from Subtype.ext e).trans (map_zero γ).symm),
        fun e => by rw [e,map_zero]; rfl⟩
    have hi : (γ z).val⁻¹ ∈ O ↔ z⁻¹ ∈ v := by rw [←hv,map_inv₀]; rfl
    rw [O.mem_nonunits_iff_or,v.mem_nonunits_iff_or,hz,hi]
  have ha : a ∈ v.nonunits := (hm a).mp (O.mem_nonunits_iff_or.mpr
    ((hu (γ a)).mpr ⟨u.val,hu'.1,hea⟩).2)
  have hne : γ a ≠ 0 := by rw [hea]; exact mul_ne_zero t.ne_zero u.ne_zero
  have han : a ≠ 0 := fun h => hne (by rw [h,map_zero])
  let π : v := ⟨a,ValuationSubring.nonunits_subset ha⟩
  refine ⟨π,?_,u,hu',hea⟩
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mpr
  apply le_antisymm
  · intro z hz
    have hn := (hm z.val).mpr (ValuationSubring.coe_mem_nonunits_iff.mpr hz)
    obtain ⟨b,hb,ez⟩ := (hu _).mp
      ⟨ValuationSubring.nonunits_subset hn,O.mem_nonunits_iff_or.mp hn⟩
    have eq : γ (z.val / a) = b * u.inv := by
      rw [map_div₀,div_eq_iff hne,ez,hea]
      calc
        t.val * b = t.val * b * (u.inv * u.val) := by rw [u.inv_val,mul_one]
        _ = _ := by ac_rfl
    have hdiv : z.val / a ∈ v := (hv _).mp (by rw [eq]; exact O.mul_mem b.val u.inv.val hb hu'.2)
    exact Ideal.mem_span_singleton.mpr
      ⟨⟨z.val / a,hdiv⟩,Subtype.ext (mul_div_cancel₀ z.val han).symm⟩
  · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (ValuationSubring.coe_mem_nonunits_iff.mp (show π.val ∈ v.nonunits from ha)))

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {D E : Type} [Field D] [Field E]

theorem decomp_of_near (v : ValuationSubring D) [IsDiscreteValuationRing v]
    (O : ValuationSubring E) (ι : D →+* E) (hv : ∀ y : D, ι y ∈ O ↔ y ∈ v)
    (F : Subfield E) (inc : ∀ y, ι y ∈ F)
    (near : ∀ x : F, x ≠ 0 → ∃ y : D, (x.val - ι y) / x.val ∈ O.nonunits)
    (t : Fˣ) (hu : ∀ x : F, (x.val ∈ O ∧ (x.val = 0 ∨ x.val⁻¹ ∉ O)) ↔
      ∃ y : F, y.val ∈ O ∧ x = t.val * y) :
    ∀ x : F, x ≠ 0 → ∃ k : ℤ, ∃ u : Fˣ, IntUnit O.toSubring u ∧ x = t.val^k * u.val := by
  let γ : D →+* F := ι.codRestrict F inc
  obtain ⟨π,hπ,u,hu',eπ⟩ := near_uniformizer v O γ hv near t hu
  intro x hx
  obtain ⟨y,w,hw,ey⟩ := near_unit O γ near x hx
  have hy : y ≠ 0 := by
    intro hz
    rw [hz,map_zero] at ey
    exact mul_ne_zero hx w.ne_zero ey.symm
  obtain ⟨k,c,hc⟩ := IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible hπ hy
  rw [Units.smul_def,Algebra.smul_def,ValuationSubring.algebraMap_apply,
    ValuationSubring.algebraMap_apply] at hc
  let c' : Fˣ := Units.map (γ.comp (algebraMap v D)).toMonoidHom c
  have hc' : IntUnit O.toSubring c' :=
    ⟨(hv _).mpr c.val.property,(hv _).mpr c.inv.property⟩
  have eγ : γ y = c'.val * (t*u).val ^ k := by
    rw [hc,map_mul,map_zpow₀,eπ]
    rfl
  refine ⟨k,c' * (u^k) * w⁻¹,(hc'.mul (hu'.zpow k)).mul hw.inv,?_⟩
  calc
    x = γ y * (w⁻¹).val := by rw [ey,mul_assoc,←Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    _ = _ := by
      rw [eγ,←unit_zpow_val,mul_zpow,Units.val_mul,unit_zpow_val t,
        Units.val_mul,Units.val_mul]
      ac_rfl

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
open LiuWeyl LiuWeyl.WG LiuWeyl.WY SatakeCount SatakeLeading
variable {K B E k Γ : Type} [Field K] [Field B] [Field E] [Field k] [Group Γ]
    [IsAlgClosed B] [IsAlgClosed K] [IsAlgClosed k] [CharZero k]
    {n r : ℕ} {q : ℕ}
    {D : Finset (Lattice r × Lattice r)} {w u : Fin n → Lattice r} {h : Lattice r}
    {G : Subgroup (M B n)ˣ} {L : Subgroup (M k n)ˣ}
    {S : Set (MvPolynomial (Bi n) ℤ)}

def LocalCriterion (S : Set (MvPolynomial (Bi n) ℤ)) (H : Subgroup (M E n)ˣ)
    (σ : Equiv.Perm (Fin n)) (g : E →+* E) (W : PowerSeries K →+* E) :=
  ∀ x, x ∈ H ↔ ICv.good S x ∧ (∀ i j, x.val i j ∈ Subfield.closure (Set.range W)) ∧
    twistMap σ g x = x

def IsCompactGroup {H : Subgroup (M E n)ˣ} (C : Subgroup H) (O : Subring E) :=
  ∀ x : H, x ∈ C ↔ ∀ i j, x.val.val i j ∈ O ∧ x.val.inv i j ∈ O

def HasParameter (F : Subfield E) (O : Subring E) (t : Fˣ) :=
  ∀ x : F, (x.val ∈ O ∧ (x.val = 0 ∨ x.val⁻¹ ∉ O)) ↔
      ∃ y : F, y.val ∈ O ∧ x = t.val*y

lemma parameter_inv {F : Subfield E} {O : Subring E} {t : Fˣ}
    (ht : HasParameter F O t) : t.inv.val ∉ O := by
  have h := (ht t.val).mpr ⟨1,O.one_mem,(mul_one _).symm⟩
  have hn : t.val.val ≠ 0 := (map_ne_zero F.subtype).mpr t.ne_zero
  have hh := h.2.resolve_left hn
  change (t⁻¹).val.val ∉ O
  rw [Units.val_inv_eq_inv_val]
  exact hh

theorem supplied_sum (p : ℕ) [Fact p.Prime] [CharP B p] [CharP E p]
    (hG : model G w D) (hL : model L u (D.image Prod.swap))
    (hS : ∀ g, g ∈ G ↔ ICv.good S g)
    (hr : ∀ d ∈ D, pairing d.1 h ≠ 0)
    (σ τ : Γ →* Equiv.Perm (Fin n)) (γ : Γ)
    (hp : ∀ δ i j, pairing (w (σ δ i)) (u (τ δ j)) = pairing (w i) (u j))
    (hf : ∀ i, grade w h (σ γ i) = grade w h i)
    (hsG : ∀ x ∈ G, ∃ y ∈ G, ∀ i j, y.val (σ γ i) (σ γ j) = x.val i j)
    (hsL : ∀ δ : Γ, ∀ b ∈ L, ∃ c ∈ L, c.val = rot (τ δ⁻¹) b.val)
    (hpin : Pinned L w u D h σ τ)
    (α : K →+* B) (j : B →+* E)
    (f : B →+* B) (hq : 1 < q) (hpw : ∀ z, f z = z^q)
    (f' : K →+* K) (hf' : ∀ z, f' z = z^q)
    (W : PowerSeries K →+* E) (g : E →+* E)
    (hW : ∀ a, W (PowerSeries.C a) = j (α a))
    (hwg : ∀ z, g (W z) = W (PowerSeries.map f' z)) (hi : Function.Injective W)
    (F : Subfield E) (O : Subring E)
    (hF : ∀ x : E, x ∈ F ↔ x ∈ Subfield.closure (Set.range W) ∧ g x = x)
    (hO : (Subfield.closure (Set.range W)).toSubring ⊓ O = W.range)
    (H : Subgroup (M E n)ˣ) (C : Subgroup H)
    (hx : LocalCriterion S H (σ γ) g W) (hC : IsCompactGroup C O)
    (t : Fˣ) (ht : Digits F O t q) (hu : HasParameter F O t)
    (dec : ∀ x : F, x ≠ 0 → ∃ i : ℤ, ∃ v : Fˣ, IntUnit O v ∧ x = t.val^i * v.val)
    (hc : ∀ x : H, ∃ (b : H) (e : Lattice r), TopShape w h t.val.val b e ∧ ∃ k ∈ C, x = b*k)
    (ι : k ≃+* ℂ) {z z' : Fin r → kˣ} {φ ψ : H → ℂ}
    (hφ : ∀ x e, TopShape w h t.val.val x e → ∀ a ∈ C, φ (x*a) = weight ι q D h z e)
    (hψ : ∀ x e, TopShape w h t.val.val x e → ∀ a ∈ C, ψ (x*a) = weight ι q D h z' e)
    (he : ∃ b : L, tor u z' = b.val.val * tor u z * rot (τ γ) b.val.inv) :
    ∀ b R, RepData C b R → ∑ x ∈ R, φ x = ∑ x ∈ R, ψ x := by
  letI := j.toAlgebra
  obtain ⟨Q,hQ⟩ := ICv.groupE j S G hS
  obtain ⟨hmin,hmax⟩ := lang_ring W (j.comp α) g f' q hq hf' hW hwg hi
  have cst : ∀ c, g (j.comp α c) = (j.comp α) (f' c) := by
    intro c
    rw [RingHom.comp_apply,←hW,hwg,PowerSeries.map_C,hW];rfl
  let P : PlaceData K E n :=
    { ρ := j.comp α, f := f', g := g, σ := σ γ, const := cst
      A := (Subfield.closure (Set.range W)).toSubring, O := O, F := F
      fixed := hF, fieldLang := hmax, ringLang := hO.symm ▸ hmin
      S := S, Q := Q, good := hQ
      stable := fun x he => (hQ _).mpr (twist_good S hS j (σ γ) hsG g x ((hQ _).mp he))
      H := H, C := C, local_mem := hx, compact_mem := hC }
  letI : CharP P.F p := ⟨fun a => by
    rw [←CharP.cast_eq_zero_iff E p a,←map_natCast P.F.subtype a,
      map_eq_zero_iff P.F.subtype P.F.subtype.injective]⟩
  exact P.local_sum p hG hL hS hr σ τ γ rfl hp hf hsG hsL hpin α j rfl f hq hpw hf'
    (t:=t) ht (parameter_inv hu) (fun x ho he => (hu x).mp ⟨ho,he⟩) dec hc ι
    (z:=z) (z':=z') (φ:=φ) (ψ:=ψ) hφ hψ he

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {D E : Type} [Field D] [Field E] {Γ : Type*}
    [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

lemma approx_quotient (ι : D →+* E) (x c : E) (hx : x ∈ closure (Set.range ι)) :
    ∃ y : D, (x - ι y) / c ∈ (Valued.v (R := E)).valuationSubring.nonunits := by
  let v := Valued.v (R := E)
  have hψ : Continuous (fun z : E => (x-z)/c) := by
    simp only [div_eq_mul_inv]
    exact (continuous_const.sub continuous_id).mul continuous_const
  have ho := (Valued.isOpen_ball E 1).preimage hψ
  obtain ⟨_,hz,y,rfl⟩ := (mem_closure_iff.mp hx) _ ho (by
    change v.restrict ((x-x)/c) < 1
    simp)
  change v.restrict ((x-ι y)/c) < 1 at hz
  have hv : v ((x-ι y)/c) < v 1 := v.restrict_lt_iff.mp (by rw [map_one]; exact hz)
  rw [map_one] at hv
  let a : v.valuationSubring := ⟨(x-ι y)/c,hv.le⟩
  exact ⟨y,ValuationSubring.coe_mem_nonunits_iff.mpr ((v.mem_maximalIdeal_iff (a := a)).mpr hv)⟩

theorem near_of_closure (ι : D →+* E) (F : Subfield E)
    (hc : ∀ x : F, x.val ∈ closure (Set.range ι)) :
    ∀ x : F, x ≠ 0 →
      ∃ y : D, (x.val - ι y) / x.val ∈ (Valued.v (R := E)).valuationSubring.nonunits :=
  fun x _ => approx_quotient ι x.val x.val (hc x)

theorem dense_of_closure (ι : D →+* E) (F : Subfield E)
    (hc : ∀ x : F, x.val ∈ closure (Set.range ι)) :
    ∀ x : F, ∃ y : D, x.val - ι y ∈ (Valued.v (R := E)).valuationSubring ∧
      (x.val - ι y = 0 ∨ (x.val - ι y)⁻¹ ∉ (Valued.v (R := E)).valuationSubring) := by
  intro x
  obtain ⟨y,hy⟩ := approx_quotient ι x.val 1 (hc x)
  rw [div_one] at hy
  exact ⟨y,ValuationSubring.nonunits_subset hy,(ValuationSubring.mem_nonunits_iff_or _).mp hy⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {D E : Type} [Field D] [Field E] {Γ : Type*}
  [LinearOrderedCommGroupWithZero Γ] [Valued E Γ]

def asUnit (F : Subfield E) {t : E} (ht : t ∈ F) (hn : t ≠ 0) : Fˣ :=
  Units.mk0 ⟨t,ht⟩ (fun h => hn (congrArg Subtype.val h))

lemma ground_facts (v : ValuationSubring D)
    [IsDiscreteValuationRing v] [Finite (IsLocalRing.ResidueField v)]
    (ι : D →+* E) (hv : ∀ d : D, ι d ∈ (Valued.v (R:=E)).valuationSubring ↔ d ∈ v)
    (F : Subfield E) (hf : (F : Set E) = closure (Set.range ι))
    (t : E) (ht : t ∈ F) (hn : t ≠ 0)
    (hp : ∀ x ∈ F,
      (x ∈ (Valued.v (R:=E)).valuationSubring ∧
        (x = 0 ∨ x⁻¹ ∉ (Valued.v (R:=E)).valuationSubring)) ↔
        ∃ y ∈ F, y ∈ (Valued.v (R:=E)).valuationSubring ∧ x = t*y) :
    let O := (Valued.v (R:=E)).valuationSubring.toSubring
    let t' := asUnit F ht hn
    Digits F O t' (Nat.card (IsLocalRing.ResidueField v)) ∧
      HasParameter F O t' ∧
      ∀ x : F, x ≠ 0 → ∃ i : ℤ, ∃ u : Fˣ, IntUnit O u ∧ x = t'.val^i * u.val := by
  let O := (Valued.v (R:=E)).valuationSubring
  have hc (x : F) : x.val ∈ closure (Set.range ι) := by rw [←hf];exact x.property
  have inc (d : D) : ι d ∈ F := by
    change ι d ∈ (F : Set E)
    rw [hf]
    exact subset_closure (Set.mem_range_self d)
  have hparam : HasParameter F O.toSubring (asUnit F ht hn) := by
    intro x
    constructor
    · intro hx
      obtain ⟨y,hy,hyo,e⟩ := (hp _ x.property).mp hx
      exact ⟨⟨y,hy⟩,hyo,Subtype.ext e⟩
    · rintro ⟨y,hy,e⟩
      exact (hp _ x.property).mpr ⟨y.val,y.property,hy,congrArg Subtype.val e⟩
  exact ⟨digits_of_residue v O ι hv F inc (dense_of_closure ι F hc) _ hparam,hparam,
    decomp_of_near v O ι hv F inc (near_of_closure ι F hc) _ hparam⟩

end SatakeData
end
end

section
noncomputable section
namespace SatakeData
variable {D K : Type} [Field D] [Field K]

/-- A nonzero periodic constant has valuation one. -/
lemma periodic_val_one (V : ValuationSubring D) {n : ℕ} (hn : 1 < n)
    {x : D} (hx : x ^ n = x) (hne : x ≠ 0) : V.valuation x = 1 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have he := congrArg V.valuation hx
  rw [map_pow,pow_succ] at he
  apply (pow_eq_one_iff_of_nonneg zero_le (by omega : j ≠ 0)).mp
  exact mul_right_cancel₀ (V.valuation.ne_zero_iff.mpr hne) (he.trans (one_mul _).symm)

theorem const_frob (p : ℕ) [Fact p.Prime] [CharP D p] (V : ValuationSubring D)
    (g : D →+* D) (ι : K →+* D) (q : ℕ)
    (hg : ∀ x : V, V.valuation (g x.val - x.val ^ q) < 1)
    (hk : ∀ a : K, ∃ m : ℕ, 1 < p^m ∧ a ^ (p^m) = a) :
    ∀ a : K, g (ι a) = ι (a ^ q) := by
  intro a
  obtain ⟨m,hm,ha⟩ := hk a
  have hx : (ι a) ^ (p^m) = ι a := by rw [←map_pow,ha]
  have hv : ι a ∈ V := by
    by_cases h : ι a = 0
    · rw [h]; exact V.zero_mem
    exact (V.valuation_le_one_iff _).mp (periodic_val_one V hm hx h).le
  have hd : (g (ι a) - (ι a)^q) ^ (p^m) = g (ι a) - (ι a)^q := by
    rw [sub_pow_char_pow,←map_pow,hx,←pow_mul,mul_comm q,pow_mul,hx]
  rw [map_pow,←sub_eq_zero]
  by_contra hn
  exact (hg ⟨ι a,hv⟩).ne (periodic_val_one V hm hd hn)

end SatakeData
end
end
