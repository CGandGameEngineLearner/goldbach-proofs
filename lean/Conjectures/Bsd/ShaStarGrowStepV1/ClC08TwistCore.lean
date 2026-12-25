import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClC03ModularCore

noncomputable section

namespace Conjectures.Bsd.SgCloneCompactV1.Twist

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.SgCloneCompactV1.Mod
open Filter Equiv
open scoped Classical

-- === EllipticRank/Star/CV.lean ===





variable {S I A D : Type}

abbrev cvLay (f : I → S) (s : S) (A D : Type) :=
  (Layout.shared f A).prod (Layout.atom s D)

def cv (I : Type) [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) : ℚ :=
  shared I A ℚ p.1 * v (p.1 Classical.ofNonempty) p.2

theorem cv_eq [Nonempty I] (v : A → D → ℚ) (p : (I → A) × D) (i : I) :
    cv I v p = shared I A ℚ p.1 * v (p.1 i) p.2 := by
  unfold cv shared
  split
  · rename_i h
    rw [h Classical.ofNonempty i]
  · simp


-- === EllipticRank/Star/Twist/Cut.lean ===




open Equiv

variable {S X Y Z : Type} {L : Layout S X} {M : Layout S Y}

structure Cut (S : Type) where
  left : Set S
  right : Set S
  disjoint : Disjoint left right
  root : S
  left_out : root ∉ left
  right_out : root ∉ right

variable {C : Cut S}

def Cut.wall (C : Cut S) := (C.left ∪ C.right)ᶜ

theorem Cut.on_wall (C : Cut S) : C.root ∈ C.wall := by
  simpa [Cut.wall] using And.intro C.left_out C.right_out

structure Fork (C : Cut S) (L : Layout S X) where
  mix : X → X → X
  local_mix (s : S) {x y x' y'} :
    L.rel s x x' → L.rel s y y' → L.rel s (mix x y) (mix x' y')
  diagonal (x : X) : mix x x = x
  rectangle (w x y z) : mix (mix w x) (mix y z) = mix w z
  left {s} : s ∈ C.left → ∀ x y, L.rel s (mix x y) x
  right {s} : s ∈ C.right → ∀ x y, L.rel s (mix x y) y

namespace Fork

def onLeft (h : ∀ s ∈ C.right, ∀ x y, L.rel s x y) : Fork C L where
  mix x _ := x
  local_mix _ _ _ _ _ hx _ := hx
  diagonal _ := rfl
  rectangle _ _ _ _ := rfl
  left _ _ _ := L.refl ..
  right hs := h _ hs

def onRight (h : ∀ s ∈ C.left, ∀ x y, L.rel s y x) : Fork C L where
  mix _ y := y
  local_mix _ _ _ _ _ _ hy := hy
  diagonal _ := rfl
  rectangle _ _ _ _ := rfl
  left hs := h _ hs
  right _ _ _ := L.refl ..

def atomLeft {a : S} (ha : a ∉ C.right) (X : Type) : Fork C (Layout.atom a X) :=
  onLeft (fun _ hs _ _ e => by subst_vars; exact (ha hs).elim)

def atomRight {a : S} (ha : a ∉ C.left) (X : Type) : Fork C (Layout.atom a X) :=
  onRight (fun _ hs _ _ e => by subst_vars; exact (ha hs).elim)

def prod (F : Fork C L) (G : Fork C M) : Fork C (L.prod M) where
  mix x y := (F.mix x.1 y.1, G.mix x.2 y.2)
  local_mix s _ _ _ _ hx hy := ⟨F.local_mix s hx.1 hy.1, G.local_mix s hx.2 hy.2⟩
  diagonal _ := Prod.ext (F.diagonal _) (G.diagonal _)
  rectangle _ _ _ _ := Prod.ext (F.rectangle ..) (G.rectangle ..)
  left hs _ _ := ⟨F.left hs _ _, G.left hs _ _⟩
  right hs _ _ := ⟨F.right hs _ _, G.right hs _ _⟩

def pow (F : Fork C L) (n : ℕ) : Fork C (L.pow n) where
  mix x y i := F.mix (x i) (y i)
  local_mix s _ _ _ _ hx hy i := F.local_mix s (hx i) (hy i)
  diagonal _ := funext fun _ => F.diagonal _
  rectangle _ _ _ _ := funext fun _ => F.rectangle ..
  left hs _ _ _ := F.left hs _ _
  right hs _ _ _ := F.right hs _ _

variable {n : ℕ}

def rotate (F : Fork C L) (σ : Perm (Fin n)) : Perm (Fin n → X) where
  toFun x i := F.mix (x i) (x (σ i))
  invFun x i := F.mix (x i) (x (σ.symm i))
  left_inv x := funext fun _ => by simp [F.rectangle, F.diagonal]
  right_inv x := funext fun _ => by simp [F.rectangle, F.diagonal]

abbrev Fixed (F : Fork C L) (u : X → ℚ) :=
  ∀ ⦃n : ℕ⦄ (σ : Perm (Fin n)) (x : Fin n → X),
    tpow u n (F.rotate σ x) = tpow u n x

theorem fixedLeft (h : ∀ s ∈ C.right, ∀ x y, L.rel s x y) (u : X → ℚ) :
    (onLeft h).Fixed u := fun _ _ _ => rfl

theorem fixedRight (h : ∀ s ∈ C.left, ∀ x y, L.rel s y x) (u : X → ℚ) :
    (onRight h).Fixed u :=
  fun _ σ x => Equiv.prod_comp σ (fun i => u (x i))

variable {F : Fork C L} {G : Fork C M} {t : X → ℚ} {u : Y → ℚ}

theorem Fixed.prod (h : F.Fixed t) (g : G.Fixed u) :
    (F.prod G).Fixed (tmul t u) := by
  intro n σ x
  simp only [tpow_apply, tmul_apply, Finset.prod_mul_distrib]
  exact congrArg₂ _ (h σ (Prod.fst ∘ x)) (g σ (Prod.snd ∘ x))

theorem Fixed.pow (h : F.Fixed t) (q : ℕ) :
    (F.pow q).Fixed (tpow t q) := by
  intro n σ x
  simp only [tpow_apply]
  rw [Finset.prod_comm]
  conv_rhs => rw [Finset.prod_comm]
  exact Finset.prod_congr rfl fun j _ => h σ (fun i => x i j)
end Fork

structure Signal (C : Cut S) (L : Layout S X) (v : X → ℚ) (Msg : Type) where
  read (s : S) (hs : s ∈ C.wall) : X → Msg
  at_site (s) (hs) : L.At s (read s hs)
  agree (s) (hs) {x} : v x ≠ 0 → read s hs x = read C.root C.on_wall x
  bit (x) : Mod.Small 0 (v x)

namespace Signal

variable {v : X → ℚ} {Msg : Type}

def msg (T : Signal C L v Msg) : X → Msg := T.read C.root C.on_wall

theorem at_root (T : Signal C L v Msg) : L.At C.root T.msg := T.at_site _ _

def map (T : Signal C L v Msg) (f : Msg → Z) : Signal C L v Z where
  read s hs := f ∘ T.read s hs
  at_site s hs _ _ h := congrArg f (T.at_site s hs _ _ h)
  agree s hs _ h := congrArg f (T.agree s hs h)
  bit := T.bit

def pow (T : Signal C L v Msg) (q : ℕ) :
    Signal C (L.pow q) (tpow v q) (Fin q → Msg) where
  read s hs x i := T.read s hs (x i)
  at_site s hs _ _ h := funext fun i => T.at_site s hs _ _ (h i)
  agree s hs _ h := funext fun i =>
    T.agree s hs (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i))
  bit x := by simpa using Mod.Small.pow_entries T.bit x

end Signal


-- === EllipticRank/Star/Twist/Stage.lean ===




open Equiv


variable {S X Y Z A : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y}

structure Stage [Fintype X] (F : Fork C L) (t : X → ℚ)
    (M : Layout S Y) (v : A → Y → ℚ) where
  Mask : Type
  [fin : Fintype Mask]
  [ne : Nonempty Mask]
  jump : A → Perm Mask
  height : ℕ
  mat : Mask → Mask → Y × X → ℚ
  pure (l r) : Mod.Pure height (M.prod L) (mat l r)
  sign : A → Mask → ℚ
  sign_small (a l) : Mod.Small 0 (sign a l)
  run (n : ℕ) (u : Fin n → A) (l r : Fin n → Mask) (σ : Perm (Fin n))
    (sym : ∀ i, u (σ i) = u i) (match_ : ∀ i, r (σ i) = jump (u i) (l i)) (y : Fin n → Y) :
    (∑ x : Fin n → X, ∏ i,
      (sign (u i) (l i) * mat (l i) (r i) (y i,x i)) *
        t (F.rotate σ x i)) =
      ∏ i, v (u i) (y i)

instance stageFinInst {S X Y A : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y} [Fintype X] {F : Fork C L} {t : X → ℚ} {v : A → Y → ℚ} (P : Stage F t M v) : Fintype P.Mask := P.fin
instance stageNeInst {S X Y A : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y} [Fintype X] {F : Fork C L} {t : X → ℚ} {v : A → Y → ℚ} (P : Stage F t M v) : Nonempty P.Mask := P.ne


variable [Fintype S]

theorem pure_prod {n k : ℕ} {f : Fin n → X → ℚ}
    (h : ∀ i, Mod.Pure k L (f i)) :
    Mod.Pure (k*n) L (fun x => ∏ i, f i x) := by
  choose g hg hk he using fun i => Mod.Pure.iff.mp (h i)
  refine Mod.Pure.iff.mpr ⟨fun s x => ∏ i, g i s x, ?_, ?_, ?_⟩
  · exact fun s _ _ hx => Finset.prod_congr rfl fun i _ => hg i s _ _ hx
  · intro s x
    simpa using Mod.Small.prod (s := Finset.univ)
      (f := fun i => g i s x) (fun i _ => hk i s x)
  · intro x
    simp_rw [he]
    rw [Finset.prod_comm]

namespace Stage

variable [Fintype X] {F : Fork C L} {t : X → ℚ} {v : A → Y → ℚ}
variable (P : Stage F t M v)

def pow (q : ℕ) :
    Stage (F.pow q) (tpow t q) (M.pow q)
      (fun u : Fin q → A => fun y => ∏ j, v (u j) (y j)) where
  Mask := Fin q → P.Mask
  jump u := Equiv.piCongrRight fun j => P.jump (u j)
  height := P.height * q
  mat l r w := ∏ j, P.mat (l j) (r j) (w.1 j,w.2 j)
  pure l r := pure_prod fun j =>
    (P.pure (l j) (r j)).pull (M := (M.pow q).prod (L.pow q))
       (a := fun w => (w.1 j,w.2 j)) (fun _ _ _ h => ⟨h.1 j,h.2 j⟩)
  sign u l := ∏ j, P.sign (u j) (l j)
  sign_small u l := by
    simpa using Mod.Small.prod (s := Finset.univ)
      (f := fun j => P.sign (u j) (l j)) (fun _ _ => P.sign_small _ _)
  run n u l r σ h g y := by
    conv_rhs => rw [Finset.prod_comm]
    have he (j : Fin q) := P.run n (fun i => u i j) (fun i => l i j) (fun i => r i j)
      σ (fun i => congrFun (h i) j) (fun i => congrFun (g i) j) (fun i => y i j)
    simp_rw [← he]
    rw [Fintype.prod_sum]
    let e : (Fin n → Fin q → X) ≃ (Fin q → Fin n → X) :=
      ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
    refine Fintype.sum_equiv e _ _ fun x => ?_
    simp only [tpow_apply, ← Finset.prod_mul_distrib]
    rw [Finset.prod_comm]; rfl

open scoped Classical

def carry [Fintype Z] {N : Layout S Z} (G : Fork C N) (w : Z → ℚ) (h : G.Fixed w) :
    Stage (G.prod F) (tmul w t) (N.prod M)
      (fun a => tmul w (v a)) where
  Mask := P.Mask
  jump := P.jump
  height := P.height
  mat l r p := P.mat l r (p.1.2,p.2.2) * if p.1.1 = p.2.1 then 1 else 0
  pure l r :=
    ((P.pure l r).pull (M := (N.prod M).prod (N.prod L))
       (a := fun p => (p.1.2,p.2.2)) (fun _ _ _ h => ⟨h.1.2,h.2.2⟩)).mul
      (Mod.Pure.eq (L := (N.prod M).prod (N.prod L))
        (M := N) (a := fun p => p.1.1) (a' := fun p => p.2.1)
        (fun _ _ _ h => h.1.1) (fun _ _ _ h => h.2.1))
  sign := P.sign
  sign_small := P.sign_small
  run n u l r σ hu hr y := by
    conv_rhs => simp only [tmul_apply, Finset.prod_mul_distrib]
    change _ = tpow w n (Prod.fst ∘ y) * ∏ i, v (u i) ((Prod.snd ∘ y) i)
    rw [← P.run n u l r σ hu hr, ← h σ, Finset.mul_sum]
    symm
    refine Fintype.sum_of_injective
      (fun x : Fin n → X => fun i => ((y i).1,x i)) ?_ _ _ ?_ ?_
    · exact fun _ _ e => funext fun i => congrArg Prod.snd (congrFun e i)
    · intro p hp
      obtain ⟨i,hi⟩ : ∃ i, (y i).1 ≠ (p i).1 := by
        by_contra! he
        exact hp ⟨Prod.snd ∘ p, funext fun i => Prod.ext (he i) rfl⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    · intro x
      rw [tpow_apply, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [tmul_apply, ↓reduceIte, mul_one]
      exact mul_left_comm _ _ _

end Stage

-- === EllipticRank/Star/Twist/Route.lean ===






variable {S X Y Z I J : Type}

theorem pure_at [Fintype S] {L : Layout S X} {s : S} {t : X → ℚ}
    (ht : L.At s t) {k : ℕ} (hk : ∀ x, Mod.Small k (t x)) :
    Mod.Pure k L t := by
  classical
  refine Mod.Pure.iff.mpr
    ⟨fun j x => if j = s then t x else 1, ?_, ?_, by simp⟩
  · intro j x y h
    by_cases e : j = s
    · subst j; simpa using ht _ _ h
    · simp [e]
  · intro j x
    dsimp only
    split
    · exact hk _
    · exact Mod.Small.one

def tag (v : Z → ℚ) (t : Z → X → ℚ) (p : X × Z) : ℚ := t p.2 p.1 * v p.2

theorem route [Fintype S] [Fintype Y] [Fintype Z] [Fintype I] [Fintype J]
    {L : Layout S X} {M : Layout S Y} {N : Layout S Z}
    {v : Z → ℚ} (hv : ∀ z, Mod.Small 0 (v z)) {t : Z → X → ℚ} {u : Z → Y → ℚ}
    {k r prec : ℕ}
    (p : S) (pick : I → Z → J) (hp : ∀ i, N.At p (pick i))
    (f : I → J → (X × Y) × Z → ℚ)
    (hf : ∀ i j, Mod.Pure k ((L.prod M).prod N) (f i j))
    (hc : Fintype.card I * Fintype.card J ≤ 2 ^ r)
    (he : ∀ z, v z ≠ 0 → ∀ x, Error prec
      (t z x - ∑ i, ∑ y, f i (pick i z) ((x, y), z) * u z y)) :
    Approx prec k r (L.prod N) (tag v t) (M.prod N) (tag v u) := by
  classical
  let sel (i : I) (j : J) (w : (X × Y) × Z) := if pick i w.2 = j then (1:ℚ) else 0
  have hs (i j) : Mod.Pure 0 ((L.prod M).prod N) (sel i j) := by
    apply pure_at (s := p)
    · intro _ _ h
      unfold sel
      rw [hp i _ _ h.2]
    · intro w
      unfold sel
      split
      · exact Mod.Small.one
      · exact Mod.Small.zero
  let A := (L.prod N).prod (M.prod N)
  let g (ij : I × J) (w : (X × Z) × (Y × Z)) :=
    f ij.1 ij.2 ((w.1.1,w.2.1),w.1.2) * sel ij.1 ij.2 ((w.1.1,w.2.1),w.1.2) *
      if w.1.2 = w.2.2 then (1:ℚ) else 0
  have l : A.Local ((L.prod M).prod N) (fun w => ((w.1.1,w.2.1),w.1.2)) :=
    fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2⟩
  have l₁ : A.Local N (fun w => w.1.2) := fun _ _ _ h => h.1.2
  have l₂ : A.Local N (fun w => w.2.2) := fun _ _ _ h => h.2.2
  have hg (ij) : Mod.Pure k A (g ij) :=
    (((hf _ _).mul (hs _ _)).pull l).mul (Mod.Pure.eq l₁ l₂)
  refine ⟨fun w => (∑ i, f i (pick i w.1.2) ((w.1.1,w.2.1),w.1.2)) *
      if w.1.2 = w.2.2 then 1 else 0,
    ⟨_, inferInstance, g, by simpa, hg, ?_⟩, ?_⟩
  · intro w
    rw [Fintype.sum_prod_type]
    simp [g, sel, mul_ite]
  · rintro ⟨x,z⟩
    rw [applyK_eq, Fintype.sum_prod_type]
    simp only [tag, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq,
      ← mul_assoc, ← Finset.sum_mul]
    rw [← sub_mul, mul_comm]
    by_cases h : v z = 0
    · rw [h, zero_mul]; exact Error.zero
    apply Error.mul_left (hv z)
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact he z h x


-- === EllipticRank/Star/Twist/Batch.lean ===




open Filter
open scoped Classical

variable {A M B : Type}

structure Menu (τ : A → Equiv.Perm M) (n : ℕ) where
  Code : Type
  [fin : Fintype Code]
  small : Fintype.card Code ≤ 2 ^ n
  left : Code → Fin n → M
  right : Code → Fin n → M
  pick : (Fin n → A) → Code
  perm : (Fin n → A) → Equiv.Perm (Fin n)
  symbol (u : Fin n → A) (i) : u (perm u i) = u i
  pair (u i) : right (pick u) (perm u i) = τ (u i) (left (pick u) i)

instance menuFinInst {A M : Type} {τ : A → Equiv.Perm M} {n : ℕ} (m : Menu τ n) : Fintype m.Code := m.fin


private theorem groupBlocks [Fintype A] [Fintype B]
    (u : B → A) (M : Type) [Fintype M] [Nonempty M] :
    ∃ (G R : Type) (_ : Fintype R) (e : ((G × M) ⊕ R) ≃ B) (word : G → A),
      Fintype.card R ≤ Fintype.card A * Fintype.card M ∧
        ∀ g m, u (e (.inl (g,m))) = word g := by
  let c (a : A) := Fintype.card {b // u b = a}
  let k := Fintype.card M
  have hk : 0 < k := Fintype.card_pos
  let G a := Fin (c a / k)
  let R a := Fin (c a % k)
  let split (a) : ((G a × M) ⊕ R a) ≃ {b // u b = a} :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        mul_comm, add_comm]
      exact Nat.mod_add_div ..)
  refine ⟨Sigma G, Sigma R, inferInstance,
    (Equiv.sumCongr (Equiv.sigmaProdDistrib G M) (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans
    ((Equiv.sigmaCongrRight split).trans (Equiv.sigmaFiberEquiv u))),
    Sigma.fst, ?_, ?_⟩
  · rw [Fintype.card_sigma, ← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun a _ => by
      rw [Fintype.card_fin]
      exact (Nat.mod_lt _ hk).le
  · rintro ⟨a,g⟩ m
    exact (split a (.inl (g,m))).property

section Matching

variable [Fintype B]

private abbrev Off (base : B → Option M) := {b // base b = none}

private abbrev Base (B M : Type) [Fintype B] (k : ℕ) :=
  {base : B → Option M // Fintype.card (Off base) ≤ k}

private abbrev Bundle (B J M : Type) [Fintype B] (k : ℕ) :=
  (b : Base B M k) × (Off b.val → J → M)

variable {J : Type} {k : ℕ}

private def leftMask (m : M) (c : Bundle B J M k) (p : J × B) : M :=
  (c.1.val p.2).getD m

private def rightMask (m : M) (c : Bundle B J M k) (p : J × B) : M :=
  if h : c.1.val p.2 = none then c.2 ⟨_,h⟩ p.1 else leftMask m c p

variable [Fintype J] [Fintype M] [Nonempty M]
variable [DecidableEq J]

private theorem matchBlocks [Fintype A] (τ : A → Equiv.Perm M) (m : M)
    (u : J × B → A) (hk : Fintype.card (J → A) * Fintype.card M ≤ k) :
    ∃ (c : Bundle B J M k) (σ : Equiv.Perm (J × B)), ∀ p,
      u (σ p) = u p ∧ rightMask m c (σ p) = τ (u p) (leftMask m c p) := by
  obtain ⟨G,R,_,e,w,hc,he⟩ := groupBlocks (fun b j => u (j,b)) M
  have hw j g x : u (j,e (.inl (g,x))) = w g j := congrFun (he g x) j
  let base (b : B) := Sum.elim (fun p : G × M => some p.2) (fun _ => none) (e.symm b)
  have l g x : base (e (.inl (g,x))) = some x := by simp [base]
  have r y : base (e (.inr y)) = none := by simp [base]
  have hbase : Fintype.card (Off base) ≤ k := by
    refine le_trans (Fintype.card_le_of_surjective
      (fun y : R => (⟨_,r y⟩ : Off base)) ?_) (hc.trans hk)
    rintro ⟨b,hb⟩
    obtain ⟨(⟨g,x⟩|y),rfl⟩ := e.surjective b
    · rw [l] at hb; cases hb
    · exact ⟨y,rfl⟩
  let c : Bundle B J M k :=
    ⟨⟨base,hbase⟩, fun b j => τ (u (j,b.val)) m⟩
  let bperm j : Equiv.Perm ((G × M) ⊕ R) :=
    Equiv.sumCongr ((Equiv.refl _).prodShear (fun g => τ (w g j))) (Equiv.refl _)
  refine ⟨c, (Equiv.refl _).prodShear (fun j => e.symm.trans ((bperm j).trans e)), ?_⟩
  rintro ⟨j,b⟩
  obtain ⟨(⟨g,x⟩|y),rfl⟩ := e.surjective b
  · simp [Equiv.prodShear_apply, bperm, hw, leftMask, rightMask, c, l]
  · simp [Equiv.prodShear_apply, bperm, leftMask, rightMask, c, r]

private theorem count :
    Fintype.card (Bundle B J M k) ≤
      Fintype.card (Option M) ^ Fintype.card B * (Fintype.card (J → M)) ^ k := by
  rw [Fintype.card_sigma]
  have hc : Fintype.card (Base B M k) ≤ _ := Fintype.card_subtype_le _
  rw [Fintype.card_fun] at hc
  refine le_trans ?_ (Nat.mul_le_mul_right _ hc)
  rw [← Finset.card_univ, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [Fintype.card_fun]
  exact pow_le_pow_right₀ Fintype.card_pos b.property

private theorem of_blocks [Fintype A] (τ : A → Equiv.Perm M)
    {n : ℕ} (e : J × B ≃ Fin n)
    (hk : Fintype.card (J → A) * Fintype.card M ≤ k)
    (small : Fintype.card (Option M) ^ Fintype.card B * (Fintype.card (J → M)) ^ k ≤ 2 ^ n) :
    Nonempty (Menu τ n) := by
  let m : M := Classical.ofNonempty
  choose pick σ h using fun (u : Fin n → A) =>
    matchBlocks τ m (u ∘ e) (k := k) hk
  refine ⟨{
    Code := Bundle B J M k
    small := count.trans small
    left := fun c i => leftMask m c (e.symm i)
    right := fun c i => rightMask m c (e.symm i)
    pick := pick
    perm := fun u => e.symm.trans ((σ u).trans e)
    symbol := ?_
    pair := ?_
  }⟩
  · intro u i
    simpa using (h u (e.symm i)).1
  · intro u i
    simpa using (h u (e.symm i)).2

end Matching

theorem batch [Fintype A] [Fintype M] [Nonempty M] (τ : A → Equiv.Perm M) :
    ∃ l : ℕ, 0 < l ∧ ∀ᶠ b : ℕ in atTop, Nonempty (Menu τ (l*b)) := by
  let d := Fintype.card (Option M)
  let l := d + 1
  let k := Fintype.card (Fin l → A) * Fintype.card M
  refine ⟨l, Nat.succ_pos _, ?_⟩
  filter_upwards [eventually_ge_atTop ((Fintype.card (Fin l → M)) ^ k)] with b hb
  let e : Fin l × Fin b ≃ Fin (l*b) := Fintype.equivOfCardEq (by simp)
  apply of_blocks τ e (k := k) le_rfl
  rw [Fintype.card_fin, show l*b = d*b+b by simp [l,add_mul], pow_add, pow_mul _ d]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := d)).le _)
    (hb.trans (Nat.lt_two_pow_self).le)


end Conjectures.Bsd.SgCloneCompactV1.Twist
