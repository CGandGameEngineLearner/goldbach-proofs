import Mathlib

/-!
Self-contained Weil subgroup and Weil degree function for global function fields:
Defines `isConst`, `gmSubgroup`, `weilSubgroup`, `weilDegFun`, `weilDegTotal` and their
homomorphism/Frobenius properties using only `Mathlib`.
-/

namespace WeilDegree
noncomputable section

open scoped Classical

abbrev GalF (F : Type) [Field F] := AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F

def isConst (p : ℕ) {F : Type} [Field F] (x : AlgebraicClosure F) : Prop :=
  ∃ d : ℕ, 0 < d ∧ x ^ (p ^ d) = x

def gmSet (p : ℕ) (F : Type) [Field F] : Set (GalF F) :=
  {g | ∀ x, isConst p x → g x = x}

def weilSet (p : ℕ) (F : Type) [Field F] : Set (GalF F) :=
  {g | ∃ d : ℕ, (∀ x, isConst p x → g x = x ^ (p ^ d)) ∨
    (∀ x, isConst p x → g⁻¹ x = x ^ (p ^ d))}

lemma isConst_map {p : ℕ} {F : Type} [Field F] (g : GalF F) {x : AlgebraicClosure F}
    (hx : isConst p x) : isConst p (g x) := by
  rcases hx with ⟨d, hd, hxd⟩
  exact ⟨d, hd, by rw [← map_pow, hxd]⟩

lemma isConst_pow {p : ℕ} {F : Type} [Field F] {x : AlgebraicClosure F}
    (hx : isConst p x) (k : ℕ) : isConst p (x ^ k) := by
  rcases hx with ⟨d, hd, hxd⟩
  exact ⟨d, hd, by rw [← pow_mul, mul_comm, pow_mul, hxd]⟩

lemma frob_pow_inj {R : Type*} [CommRing R] [IsReduced R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (d : ℕ) : Function.Injective (fun x : R => x ^ (p ^ d)) := by
  induction d with
  | zero => intro x y h; simpa using h
  | succ d ih =>
    intro x y h
    apply ih
    have h' : (x ^ p ^ d) ^ p = (y ^ p ^ d) ^ p := by simpa [pow_succ, pow_mul] using h
    exact frobenius_inj R p h'

section WithField
variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [Algebra (RatFunc (ZMod p)) F]

lemma charP_F : CharP F p :=
  CharP.of_ringHom_of_ne_zero (algebraMap (RatFunc (ZMod p)) F) p (Fact.out : p.Prime).ne_zero

lemma charP_B : CharP (AlgebraicClosure F) p := by
  have : CharP F p := charP_F p F
  exact CharP.of_ringHom_of_ne_zero (algebraMap F (AlgebraicClosure F)) p (Fact.out : p.Prime).ne_zero

def gmSubgroup : Subgroup (GalF F) where
  carrier := gmSet p F
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {a b} ha hb x hx => by rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
  inv_mem' := fun ha x hx => (AlgEquiv.symm_apply_eq _).mpr (ha x hx).symm

lemma weil_mul_mem {a b : GalF F}
    (ha : a ∈ weilSet p F) (hb : b ∈ weilSet p F) : a * b ∈ weilSet p F := by
  have : CharP (AlgebraicClosure F) p := charP_B p F
  rcases ha with ⟨d₁, h₁ | h₁⟩ <;> rcases hb with ⟨d₂, h₂ | h₂⟩
  · refine ⟨d₁ + d₂, Or.inl fun x hx => ?_⟩
    rw [AlgEquiv.mul_apply, h₂ x hx, h₁ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]
  · by_cases hle : d₂ ≤ d₁
    · refine ⟨d₁ - d₂, Or.inl fun x hx => ?_⟩
      have hb_eq : x = (b x) ^ (p ^ d₂) := by simpa using h₂ (b x) (isConst_map b hx)
      rw [AlgEquiv.mul_apply, h₁ _ (isConst_map b hx)]
      conv_rhs => rw [hb_eq]
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
    · have hlt : d₁ < d₂ := Nat.lt_of_not_ge hle
      refine ⟨d₂ - d₁, Or.inr fun x hx => ?_⟩
      have h1 : (a * b)⁻¹ x = b⁻¹ (a⁻¹ x) := by rw [mul_inv_rev]; rfl
      rw [h1, h₂ _ (isConst_map a⁻¹ hx)]
      have hx_eq : x = (a⁻¹ x) ^ (p ^ d₁) := by simpa using h₁ _ (isConst_map a⁻¹ hx)
      conv_rhs => rw [hx_eq]
      rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hlt.le]
  · by_cases hle : d₁ ≤ d₂
    · refine ⟨d₂ - d₁, Or.inl fun x hx => ?_⟩
      rw [AlgEquiv.mul_apply, h₂ x hx]
      apply frob_pow_inj p d₁
      dsimp only
      have heq : x ^ (p ^ d₂) = (a (x ^ (p ^ d₂))) ^ (p ^ d₁) := by
        simpa using h₁ (a (x ^ (p ^ d₂))) (isConst_map a (isConst_pow hx _))
      rw [← heq, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
    · have hlt : d₂ < d₁ := Nat.lt_of_not_ge hle
      refine ⟨d₁ - d₂, Or.inr fun x hx => ?_⟩
      have h1 : (a * b)⁻¹ x = b⁻¹ (a⁻¹ x) := by rw [mul_inv_rev]; rfl
      rw [h1]
      apply frob_pow_inj p d₂
      dsimp only
      have heq : a⁻¹ x = (b⁻¹ (a⁻¹ x)) ^ (p ^ d₂) := by
        simpa using h₂ _ (isConst_map b⁻¹ (isConst_map a⁻¹ hx))
      rw [← heq, h₁ x hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
  · refine ⟨d₁ + d₂, Or.inr fun x hx => ?_⟩
    have h1 : (a * b)⁻¹ x = b⁻¹ (a⁻¹ x) := by rw [mul_inv_rev]; rfl
    rw [h1, h₁ x hx, h₂ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]

def weilSubgroup : Subgroup (GalF F) where
  carrier := weilSet p F
  one_mem' := ⟨0, Or.inl fun x _ => by simp⟩
  mul_mem' := fun ha hb => weil_mul_mem p F ha hb
  inv_mem' := fun ha => by
    rcases ha with ⟨d, h | h⟩
    · exact ⟨d, Or.inr fun x hx => by simpa using h x hx⟩
    · exact ⟨d, Or.inl fun x hx => h x hx⟩

lemma gm_le_weil : gmSubgroup p F ≤ weilSubgroup p F :=
  fun _ hg => ⟨0, Or.inl fun x hx => by simpa using hg x hx⟩

lemma exists_const_ne_pow {d : ℕ} (hd : 0 < d) :
    ∃ x : AlgebraicClosure F, isConst p x ∧ x ^ (p ^ d) ≠ x := by
  have : CharP (AlgebraicClosure F) p := charP_B p F
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hlt : p ^ d < p ^ (d + 1) := Nat.pow_lt_pow_right hp (Nat.lt_succ_self d)
  let P : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (p ^ (d + 1)) - Polynomial.X
  have hder : Polynomial.derivative P = -1 := by
    simp only [P, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have hd0 : ((p ^ (d + 1) : ℕ) : AlgebraicClosure F) = 0 := by
      rw [CharP.cast_eq_zero_iff (AlgebraicClosure F) p]
      exact dvd_pow_self p (Nat.succ_ne_zero d)
    simp [hd0]
  have hsep : P.Separable := ⟨0, -1, by simp [hder]⟩
  have hcard : P.roots.toFinset.card = p ^ (d + 1) := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits P)]
    have hdeg1 : (Polynomial.X : Polynomial (AlgebraicClosure F)).natDegree <
        ((Polynomial.X : Polynomial (AlgebraicClosure F)) ^ (p ^ (d + 1))).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact Nat.one_lt_pow (Nat.succ_ne_zero d) hp
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
  let Q : Polynomial (AlgebraicClosure F) := Polynomial.X ^ (p ^ d) - Polynomial.X
  have hQne : Q ≠ 0 := by
    intro h0
    have hdeg1 : (Polynomial.X : Polynomial (AlgebraicClosure F)).natDegree <
        ((Polynomial.X : Polynomial (AlgebraicClosure F)) ^ (p ^ d)).natDegree := by
      rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
      exact Nat.one_lt_pow hd.ne' hp
    have hdegQ : Q.natDegree = p ^ d := by
      dsimp only [Q]
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
    rw [h0, Polynomial.natDegree_zero] at hdegQ
    exact (Nat.pow_pos (Fact.out : p.Prime).pos).ne' hdegQ.symm
  have hcardQ : Q.roots.toFinset.card ≤ p ^ d := by
    calc Q.roots.toFinset.card ≤ Q.roots.card := Multiset.toFinset_card_le _
      _ ≤ Q.natDegree := Polynomial.card_roots' Q
      _ ≤ p ^ d := by
        have hdeg1 : (Polynomial.X : Polynomial (AlgebraicClosure F)).natDegree <
            ((Polynomial.X : Polynomial (AlgebraicClosure F)) ^ (p ^ d)).natDegree := by
          rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
          exact Nat.one_lt_pow hd.ne' hp
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg1, Polynomial.natDegree_X_pow]
  have hnot : ¬ (P.roots.toFinset ⊆ Q.roots.toFinset) := fun hsub => by
    have := Finset.card_le_card hsub; omega
  obtain ⟨x, hxP, hxQ⟩ := Finset.not_subset.mp hnot
  have hxP' : x ^ (p ^ (d + 1)) = x := by
    have h := (Polynomial.mem_roots (by
      intro h0; rw [h0, Polynomial.roots_zero] at hxP; simp at hxP)).mp (Multiset.mem_toFinset.mp hxP)
    simpa [P, sub_eq_zero] using h
  have hxQ' : x ^ (p ^ d) ≠ x := fun heq => hxQ (by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQne]; simpa [Q, sub_eq_zero] using heq)
  exact ⟨x, ⟨d + 1, Nat.succ_pos d, hxP'⟩, hxQ'⟩

lemma weil_deg_unique {d₁ d₂ : ℕ} {g : GalF F}
    (h1 : ∀ x, isConst p x → g x = x ^ (p ^ d₁))
    (h2 : ∀ x, isConst p x → g x = x ^ (p ^ d₂)) : d₁ = d₂ := by
  have : CharP (AlgebraicClosure F) p := charP_B p F
  by_contra hne
  wlog hlt : d₁ < d₂ generalizing d₁ d₂
  · exact this h2 h1 (Ne.symm hne) (by omega)
  obtain ⟨x, hx, hxn⟩ := exists_const_ne_pow p F (by omega : 0 < d₂ - d₁)
  have heq : x ^ (p ^ d₁) = x ^ (p ^ d₂) := (h1 x hx).symm.trans (h2 x hx)
  have heq' : x ^ (p ^ d₁) = (x ^ (p ^ (d₂ - d₁))) ^ (p ^ d₁) := by
    rw [← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]; exact heq
  exact hxn (frob_pow_inj p d₁ heq').symm

lemma weil_deg_sign_excl {d₁ d₂ : ℕ} {g : GalF F}
    (h1 : ∀ x, isConst p x → g x = x ^ (p ^ d₁))
    (h2 : ∀ x, isConst p x → g⁻¹ x = x ^ (p ^ d₂)) : d₁ = 0 ∧ d₂ = 0 := by
  have h12 : ∀ x : AlgebraicClosure F, isConst p x → x ^ (p ^ (d₁ + d₂)) = x := by
    intro x hx
    have ha := h1 (g⁻¹ x) (isConst_map g⁻¹ hx)
    have hgx : g (g⁻¹ x) = x := AlgEquiv.apply_symm_apply g x
    rw [hgx, h2 x hx, ← pow_mul, ← pow_add, add_comm] at ha
    exact ha.symm
  have h0 : d₁ + d₂ = 0 := by
    by_contra hne
    obtain ⟨x, hx, hxn⟩ := exists_const_ne_pow p F (Nat.pos_of_ne_zero hne)
    exact hxn (h12 x hx)
  omega

def weilDegFun (g : weilSubgroup p F) : ℤ :=
  if h : ∃ d : ℕ, ∀ x, isConst p x → g.val x = x ^ (p ^ d) then
    (h.choose : ℤ)
  else
    -((g.property.choose : ℤ))

lemma weilDegFun_pos {g : weilSubgroup p F} {d : ℕ}
    (h : ∀ x, isConst p x → g.val x = x ^ (p ^ d)) :
    weilDegFun p F g = (d : ℤ) := by
  have hex : ∃ d : ℕ, ∀ x, isConst p x → g.val x = x ^ (p ^ d) := ⟨d, h⟩
  simp only [weilDegFun, dite_eq_left, hex]
  exact_mod_cast weil_deg_unique p F hex.choose_spec h

lemma weilDegFun_neg {g : weilSubgroup p F} {d : ℕ}
    (h : ∀ x, isConst p x → g.val⁻¹ x = x ^ (p ^ d)) :
    weilDegFun p F g = -(d : ℤ) := by
  by_cases hex : ∃ d' : ℕ, ∀ x, isConst p x → g.val x = x ^ (p ^ d')
  · rcases hex with ⟨d', hd'⟩
    obtain ⟨rfl, rfl⟩ := weil_deg_sign_excl p F hd' h
    simpa using weilDegFun_pos p F hd'
  · simp only [weilDegFun, hex, ↓reduceDIte]
    rcases g.property.choose_spec with hpos | hneg
    · exact (hex ⟨_, hpos⟩).elim
    · congr 1
      exact_mod_cast weil_deg_unique p F hneg h

def weilDegHom : weilSubgroup p F →* Multiplicative ℤ where
  toFun g := Multiplicative.ofAdd (weilDegFun p F g)
  map_one' := by
    change Multiplicative.ofAdd (weilDegFun p F 1) = 1
    rw [weilDegFun_pos p F (d := 0) (fun _ _ => by simp)]
    rfl
  map_mul' a b := by
    have : CharP (AlgebraicClosure F) p := charP_B p F
    apply Multiplicative.toAdd.injective
    change weilDegFun p F (a * b) = weilDegFun p F a + weilDegFun p F b
    rcases a.property with ⟨d₁, h₁ | h₁⟩ <;> rcases b.property with ⟨d₂, h₂ | h₂⟩
    · rw [weilDegFun_pos p F h₁, weilDegFun_pos p F h₂]
      have hmul : ∀ x, isConst p x → (a * b).val x = x ^ (p ^ (d₁ + d₂)) := fun x hx => by
        change a.val (b.val x) = _
        rw [h₂ x hx, h₁ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]
      rw [weilDegFun_pos p F hmul]; push_cast; ring
    · rw [weilDegFun_pos p F h₁, weilDegFun_neg p F h₂]
      by_cases hle : d₂ ≤ d₁
      · have hmul : ∀ x, isConst p x → (a * b).val x = x ^ (p ^ (d₁ - d₂)) := fun x hx => by
          have hb_eq : x = (b.val x) ^ (p ^ d₂) := by simpa using h₂ (b.val x) (isConst_map b.val hx)
          change a.val (b.val x) = _
          rw [h₁ _ (isConst_map b.val hx)]
          conv_rhs => rw [hb_eq]
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hle]
        rw [weilDegFun_pos p F hmul]; omega
      · have hlt : d₁ < d₂ := Nat.lt_of_not_ge hle
        have hmul : ∀ x, isConst p x → (a * b).val⁻¹ x = x ^ (p ^ (d₂ - d₁)) := fun x hx => by
          have h1' : (a.val * b.val)⁻¹ x = b.val⁻¹ (a.val⁻¹ x) := by rw [mul_inv_rev]; rfl
          change (a.val * b.val)⁻¹ x = _
          rw [h1', h₂ _ (isConst_map a.val⁻¹ hx)]
          have hx_eq : x = (a.val⁻¹ x) ^ (p ^ d₁) := by simpa using h₁ _ (isConst_map a.val⁻¹ hx)
          conv_rhs => rw [hx_eq]
          rw [← pow_mul, ← pow_add, Nat.add_sub_of_le hlt.le]
        rw [weilDegFun_neg p F hmul]; omega
    · rw [weilDegFun_neg p F h₁, weilDegFun_pos p F h₂]
      by_cases hle : d₁ ≤ d₂
      · have hmul : ∀ x, isConst p x → (a * b).val x = x ^ (p ^ (d₂ - d₁)) := fun x hx => by
          change a.val (b.val x) = _
          rw [h₂ x hx]
          apply frob_pow_inj p d₁
          dsimp only
          have heq : x ^ (p ^ d₂) = (a.val (x ^ (p ^ d₂))) ^ (p ^ d₁) := by
            simpa using h₁ (a.val (x ^ (p ^ d₂))) (isConst_map a.val (isConst_pow hx _))
          rw [← heq, ← pow_mul, ← pow_add, Nat.sub_add_cancel hle]
        rw [weilDegFun_pos p F hmul]; omega
      · have hlt : d₂ < d₁ := Nat.lt_of_not_ge hle
        have hmul : ∀ x, isConst p x → (a * b).val⁻¹ x = x ^ (p ^ (d₁ - d₂)) := fun x hx => by
          have h1' : (a.val * b.val)⁻¹ x = b.val⁻¹ (a.val⁻¹ x) := by rw [mul_inv_rev]; rfl
          change (a.val * b.val)⁻¹ x = _
          rw [h1']
          apply frob_pow_inj p d₂
          dsimp only
          have heq : a.val⁻¹ x = (b.val⁻¹ (a.val⁻¹ x)) ^ (p ^ d₂) := by
            simpa using h₂ _ (isConst_map b.val⁻¹ (isConst_map a.val⁻¹ hx))
          rw [← heq, h₁ x hx, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le]
        rw [weilDegFun_neg p F hmul]; omega
    · rw [weilDegFun_neg p F h₁, weilDegFun_neg p F h₂]
      have hmul : ∀ x, isConst p x → (a * b).val⁻¹ x = x ^ (p ^ (d₁ + d₂)) := fun x hx => by
        have h1' : (a.val * b.val)⁻¹ x = b.val⁻¹ (a.val⁻¹ x) := by rw [mul_inv_rev]; rfl
        change (a.val * b.val)⁻¹ x = _
        rw [h1', h₁ x hx, h₂ _ (isConst_pow hx _), ← pow_mul, ← pow_add, add_comm]
      rw [weilDegFun_neg p F hmul]; push_cast; ring

lemma weilDegHom_ker :
    (weilDegHom p F).ker = (gmSubgroup p F).subgroupOf (weilSubgroup p F) := by
  ext g
  simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  constructor
  · intro hg
    have h0 : weilDegFun p F g = 0 := congrArg Multiplicative.toAdd hg
    rcases g.property with ⟨d, h | h⟩
    · rw [weilDegFun_pos p F h] at h0
      have hd : d = 0 := by omega
      subst hd
      intro x hx; simpa using h x hx
    · rw [weilDegFun_neg p F h] at h0
      have hd : d = 0 := by omega
      subst hd
      intro x hx
      have h1 : g.val⁻¹ x = x := by simpa using h x hx
      exact (AlgEquiv.symm_apply_eq _).mp h1 |>.symm
  · intro hg
    change Multiplicative.ofAdd (weilDegFun p F g) = 1
    rw [weilDegFun_pos p F (d := 0) (fun x hx => by simpa using hg x hx)]
    rfl

def weilDegTotal (g : GalF F) : ℤ :=
  if hg : g ∈ weilSubgroup p F then weilDegFun p F ⟨g, hg⟩ else 0

lemma weilDegTotal_one : weilDegTotal p F 1 = 0 := by
  simp only [weilDegTotal, (weilSubgroup p F).one_mem, ↓reduceDIte]
  exact weilDegFun_pos p F (d := 0) (fun _ _ => by simp)

lemma weilDegTotal_mul {g h : GalF F} (hg : g ∈ weilSubgroup p F) (hh : h ∈ weilSubgroup p F) :
    weilDegTotal p F (g * h) = weilDegTotal p F g + weilDegTotal p F h := by
  have hgh : g * h ∈ weilSubgroup p F := (weilSubgroup p F).mul_mem hg hh
  simp only [weilDegTotal, hg, hh, hgh, ↓reduceDIte]
  exact congrArg Multiplicative.toAdd ((weilDegHom p F).map_mul ⟨g, hg⟩ ⟨h, hh⟩)

lemma weilDegTotal_inv {g : GalF F} (hg : g ∈ weilSubgroup p F) :
    weilDegTotal p F g⁻¹ = -weilDegTotal p F g := by
  have h1 := weilDegTotal_mul p F hg ((weilSubgroup p F).inv_mem hg)
  rw [mul_inv_cancel, weilDegTotal_one] at h1
  omega

lemma weilDegTotal_eq_zero_of_gm {g : GalF F} (hg : g ∈ gmSubgroup p F) :
    weilDegTotal p F g = 0 := by
  have hgw : g ∈ weilSubgroup p F := gm_le_weil p F hg
  simp only [weilDegTotal, hgw, ↓reduceDIte]
  exact weilDegFun_pos p F (d := 0) (fun x hx => by simpa using hg x hx)

lemma mem_gmSubgroup_of_weilDegTotal_eq_zero {g : GalF F}
    (hg : g ∈ weilSubgroup p F) (h0 : weilDegTotal p F g = 0) :
    g ∈ gmSubgroup p F := by
  simp only [weilDegTotal, hg, ↓reduceDIte] at h0
  have hker : (⟨g, hg⟩ : weilSubgroup p F) ∈ (weilDegHom p F).ker := by
    rw [MonoidHom.mem_ker]
    change Multiplicative.ofAdd (weilDegFun p F ⟨g, hg⟩) = 1
    rw [h0]; rfl
  rw [weilDegHom_ker] at hker
  exact hker

lemma weilDegTotal_of_frob {g : GalF F} (d : ℕ)
    (hd : ∀ x : AlgebraicClosure F, isConst p x → g x = x ^ (p ^ d)) :
    weilDegTotal p F g = (d : ℤ) := by
  have hg : g ∈ weilSubgroup p F := ⟨d, Or.inl hd⟩
  simp only [weilDegTotal, hg, ↓reduceDIte]
  exact weilDegFun_pos p F hd

lemma weilDegTotal_of_inv_frob {g : GalF F} (d : ℕ)
    (hd : ∀ x : AlgebraicClosure F, isConst p x → g⁻¹ x = x ^ (p ^ d)) :
    weilDegTotal p F g = -(d : ℤ) := by
  have hg : g ∈ weilSubgroup p F := ⟨d, Or.inr hd⟩
  simp only [weilDegTotal, hg, ↓reduceDIte]
  exact weilDegFun_neg p F hd

end WithField

end
end WeilDegree
