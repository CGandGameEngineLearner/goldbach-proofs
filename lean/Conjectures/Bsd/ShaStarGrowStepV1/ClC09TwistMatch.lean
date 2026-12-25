import Mathlib
import Conjectures.Bsd.ShaStarGrowStepV1.P00Ifaces
import Conjectures.Bsd.ShaStarGrowStepV1.ClC05StarPower
import Conjectures.Bsd.ShaStarGrowStepV1.ClC07aModAddPad
import Conjectures.Bsd.ShaStarGrowStepV1.ClC08TwistCore

noncomputable section

namespace Conjectures.Bsd.SgCloneCompactV1.Twist

open Conjectures.Bsd.ShaAvInitialBaseV1
open Conjectures.Bsd.ShaAvInitialBaseV1.OAI.NumberTheory.Transcendence.Tensor
open Conjectures.Bsd.SgCloneCompactV1.Mod
open Conjectures.Bsd.SgCloneCompactV1.Pump
open Filter Equiv
open scoped Classical

-- === EllipticRank/Star/Twist/Shift.lean ===




open Pump Equiv


variable {S X Y Z I : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y} {N : Layout S Z}

def twist (F : Fork C L) (t : X → ℚ) {n : ℕ} {v : Z → ℚ} (T : Signal C N v (Perm (Fin n))) :=
  tag v (fun z x => tpow t n (F.rotate (T.msg z) x))

variable {n k : ℕ} {v : Z → ℚ}

private theorem site
    (F : Fork C L) (G : Fork C M) (T : Signal C N v (Perm (Fin n)))
    (s : S) (f : I → X × Y → ℚ) (hf : ∀ i, (L.prod M).At s (f i))
    (hk : ∀ i w, Mod.Small k (f i w)) (a b : Fin n → I) :
    ∃ g, (((L.pow n).prod (M.pow n)).prod N).At s g ∧
      (∀ w, Mod.Small (k*n) (g w)) ∧
      ∀ z, v z ≠ 0 → b = a ∘ (T.msg z).symm → ∀ x y,
        g ((x,y),z) = ∏ i, f (a i) (F.rotate (T.msg z) x i, G.rotate (T.msg z) y i) := by
  let eval (c : Fin n → I) (x : Fin n → X) (y : Fin n → Y) :=
    ∏ i, f (c i) (x i, y i)
  have loc (c) {x x' : Fin n → X} {y y' : Fin n → Y}
      (hx : ∀ i, L.rel s (x i) (x' i)) (hy : ∀ i, M.rel s (y i) (y' i)) :
      eval c x y = eval c x' y' :=
    Finset.prod_congr rfl fun i _ => hf _ _ _ ⟨hx i,hy i⟩
  have sm (c x y) : Mod.Small (k*n) (eval c x y) := by
    have : Mod.Small (k * (Finset.univ (α := Fin n)).card) (eval c x y) :=
      Mod.Small.prod (fun i _ => hk _ _)
    simpa using this
  by_cases hl : s ∈ C.left
  · refine ⟨fun w => eval a w.1.1 w.1.2, fun _ _ h => loc a h.1.1 h.1.2,
      fun _ => sm .., fun z _ _ x y => ?_⟩
    exact (loc a (x := F.rotate (T.msg z) x) (y := G.rotate (T.msg z) y)
      (fun i => F.left hl _ _) (fun i => G.left hl _ _)).symm
  by_cases hr : s ∈ C.right
  · refine ⟨fun w => eval b w.1.1 w.1.2, fun _ _ h => loc b h.1.1 h.1.2,
      fun _ => sm .., fun z _ e x y => ?_⟩
    change eval b x y = _
    unfold eval
    rw [← Equiv.prod_comp (T.msg z),e]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    symm
    exact hf _ _ _ ⟨F.right hr _ _, G.right hr _ _⟩
  have hw : s ∈ C.wall := by simpa [Cut.wall] using And.intro hl hr
  refine ⟨fun w => eval a (F.rotate (T.read s hw w.2) w.1.1)
      (G.rotate (T.read s hw w.2) w.1.2), ?_, fun _ => sm .., ?_⟩
  · intro p q h
    dsimp only
    rw [T.at_site s hw _ _ h.2]
    exact loc a (fun i => F.local_mix s (h.1.1 _) (h.1.1 _))
      (fun i => G.local_mix s (h.1.2 _) (h.1.2 _))
  · intro z hz _ x y
    dsimp only
    rw [T.agree s hw hz]; rfl

variable [Fintype S] [Fintype Y]

private theorem tiles
    (F : Fork C L) (G : Fork C M) (T : Signal C N v (Perm (Fin n)))
    (w : I → X → ℚ) (u : Y → ℚ) (fix : G.Fixed u)
    (hw : ∀ i, ∃ f, Mod.Pure k (L.prod M) f ∧ ∀ x, w i x = ∑ y, f (x,y) * u y)
    (a b : Fin n → I) :
    ∃ g, Mod.Pure (k*n) (((L.pow n).prod (M.pow n)).prod N) g ∧
      ∀ z, v z ≠ 0 → b = a ∘ (T.msg z).symm → ∀ x,
        (∑ y, g ((x,y),z) * tpow u n y) = message w a (F.rotate (T.msg z) x) := by
  choose f hf e using hw
  choose h hh hk he using fun i => Mod.Pure.iff.mp (hf i)
  choose g gh gk ge using fun s => site F G T s (fun i => h i s)
    (fun i => hh i s) (fun i => hk i s) a b
  refine ⟨fun p => ∏ s, g s p, Mod.Pure.iff.mpr
    ⟨g,gh,gk,fun _ => rfl⟩, ?_⟩
  intro z hz hb x
  simp only [message,e,Fintype.prod_sum]
  apply Fintype.sum_equiv (G.rotate (T.msg z))
  intro y
  simp only [ge _ z hz hb, Finset.prod_mul_distrib, he]
  rw [Finset.prod_comm, ← fix (T.msg z) y]
  rfl

variable {t : X → ℚ} {u : Y → ℤ} {prec : ℕ}

theorem shift [Finite X]
    (P : Book L t M u prec) (hu : ∃ y, u y = 1)
    (F : Fork C L) (G : Fork C M) (fix : G.Fixed (fun y => (u y : ℚ))) :
    ∃ k, ∀ (n : ℕ) {Z : Type} [Fintype Z] {N : Layout S Z} {v : Z → ℚ}
      (T : Signal C N v (Perm (Fin n))),
    Approx (prec*n) (k*n) (2*(P.bits*n))
      ((L.pow n).prod N) (twist F t T)
      ((M.pow n).prod N) (tmul (tpow (fun y => (u y : ℚ)) n) v) := by
  let : Nonempty S := ⟨C.root⟩
  choose cost f hf e using fun i => (P.valid i).kernel hu
  let k := Finset.univ.sup cost
  refine ⟨k, ?_⟩
  intro n Z _ N v T
  let W := P.train.use n
  let perm (a : W) (σ : Perm (Fin n)) : W :=
    ⟨a.val ∘ σ.symm, (P.train.perm _ _ _).mpr a.property⟩
  let pick a z := perm a (T.msg z)
  choose g hg ge using fun (a b : W) =>
    tiles F G T P.w _ fix (k := k)
      (fun i => ⟨f i, (hf i).mono (Finset.le_sup (Finset.mem_univ i)), e i⟩)
      a b
  refine route (t := fun z x => tpow t n (F.rotate (T.msg z) x))
    (u := fun _ => tpow (fun y => (u y : ℚ)) n) T.bit C.root pick
    (fun a _ _ h => congrArg (perm a) (T.at_root _ _ h)) g hg ?_ ?_
  · rw [Fintype.card_coe, two_mul, pow_add]
    exact Nat.mul_le_mul (P.train.card _) (P.train.card _)
  · intro z hz x
    have err := P.train.error n (F.rotate (T.msg z) x)
    rw [← Finset.sum_attach] at err
    simp_rw [ge _ (pick _ z) z hz (show (pick _ z).val = _ from rfl)]
    exact err


-- === EllipticRank/Star/Twist/Wire.lean ===




open Equiv


variable {S X A : Type} {C : Cut S} {s t : S}

def bridge (hs : s ∉ C.right) (ht : t ∉ C.left) (X : Type) :
    Fork C (Layout.wire s t X) :=
  (Fork.atomLeft hs _).prod (Fork.atomRight ht _)

open scoped Classical

private theorem contract [Fintype X] (hs : s ∉ C.right) (ht : t ∉ C.left)
    {n : ℕ} (σ : Perm (Fin n)) (l r : Fin n → X → ℚ) (scl : Fin n → ℚ) :
    (∑ x : Fin n → X × X, ∏ i, (scl i * (l i (x i).1 * r i (x i).2)) *
        wire X ℚ ((bridge hs ht X).rotate σ x i)) =
      ∏ i, scl i * (∑ d, l i d * r (σ i) d) := by
  have e (i) : scl i * (∑ d, l i d * r (σ i) d) =
      ∑ d : X × X, (scl i * (l i d.1 * r (σ i) d.2)) * wire X ℚ d := by
    simp [Fintype.sum_prod_type, wire, Finset.mul_sum]
  simp_rw [e]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv ((bridge hs ht X).rotate σ) _ _ fun x => ?_
  simp only [Finset.prod_mul_distrib]
  rw [← Equiv.prod_comp σ (fun i => r i (x i).2)]
  rfl

private def costSign (a : A) (l : A → Bool) : ℚ := if l a then 1 else -1

private def changeMask (a : A) : Perm (A → Bool) :=
  Equiv.piCongrRight fun i => if i = a then Equiv.swap true false else Equiv.refl _

private def overlayMat [Fintype A] (m : A → ℚ) (l : A → Bool) : ℚ :=
  ∑ i, if l i then m i else 0

private theorem flipped [Fintype A] (m : A → ℚ) (l : A → Bool) (a : A) :
    costSign a l * (overlayMat m l - overlayMat m (changeMask a l)) = m a := by
  rw [overlayMat, overlayMat, ← Finset.sum_sub_distrib, Finset.sum_eq_single a]
  · cases e : l a <;> simp [e, costSign, changeMask]
  · intro i _ h
    simp [changeMask, h]
  simp

variable [Fintype X] [Fintype A] (L R : A → X → ℚ)

private theorem matrices (hl : ∀ a x, Whole (L a x)) (hr : ∀ a x, Whole (R a x)) :
    ∃ (lm rm : (A → Bool) → X → X ⊕ X → ℚ) (b c : ℕ),
      (∀ l x d, Mod.Small b (lm l x d)) ∧ (∀ r y d, Mod.Small c (rm r y d)) ∧
      ∀ l a x y, costSign a l * ∑ d, lm l x d * rm (changeMask a l) y d =
        L a x * R a y := by
  let W x y a := L a x * R a y
  have ow x y l : Whole (overlayMat (W x y) l) := by
    apply Whole.sum
    intro a _
    split
    · exact (hl a x).mul (hr a y)
    · exact Whole.zero
  let δ (x y : X) : ℚ := if x = y then 1 else 0
  have od x y : Whole (δ x y) := by
    unfold δ; split
    · exact Whole.one
    · exact Whole.zero
  let lm l x := Sum.elim (fun y => overlayMat (W x y) l) (δ x)
  let rm r y := Sum.elim (δ y) (fun x => -overlayMat (W x y) r)
  obtain ⟨b,hb⟩ := Mod.Small.exists_forall
    (f := fun p : (A → Bool) × X × (X ⊕ X) => lm p.1 p.2.1 p.2.2) (by
      rintro ⟨l,x,d|d⟩
      · exact ow x d l
      · exact od x d)
  obtain ⟨c,hc⟩ := Mod.Small.exists_forall
    (f := fun p : (A → Bool) × X × (X ⊕ X) => rm p.1 p.2.1 p.2.2) (by
      rintro ⟨r,y,d|d⟩
      · exact od y d
      · simpa [rm] using Whole.zero.sub (ow d y r))
  refine ⟨lm,rm,b,c,fun _ _ _ => hb (_,_,_), fun _ _ _ => hc (_,_,_), ?_⟩
  intro l a x y
  simpa [Fintype.sum_sum_type, lm, rm, δ, ← sub_eq_add_neg, W] using flipped (W x y) l a

theorem wireStage [Fintype S] (hs : s ∉ C.right) (ht : t ∉ C.left)
    (hl : ∀ a x, Whole (L a x)) (hr : ∀ a x, Whole (R a x)) :
    Nonempty (Stage (bridge hs ht (X ⊕ X)) (wire _ ℚ)
      (Layout.wire s t X) (fun a => tmul (L a) (R a))) := by
  obtain ⟨lm,rm,b,c,hb,hc,hm⟩ := matrices L R hl hr
  refine ⟨{
    Mask := A → Bool
    jump := changeMask
    height := b+c
    mat := fun l r p => lm l p.1.1 p.2.1 * rm r p.1.2 p.2.2
    pure := ?_
    sign := costSign
    sign_small := ?_
    run := ?_
  }⟩
  · intro l r
    apply Mod.Pure.mul
    · refine pure_at (s := s) ?_ (fun _ => hb _ _ _)
      intro p q h
      dsimp only
      rw [h.1.1 rfl, h.2.1 rfl]
    · refine pure_at (s := t) ?_ (fun _ => hc _ _ _)
      intro p q h
      dsimp only
      rw [h.1.2 rfl, h.2.2 rfl]
  · intro a l
    unfold costSign
    split
    · exact Mod.Small.one
    · exact ⟨by norm_num, -1, by norm_num⟩
  · intro n u l r σ hσ h y
    refine (contract hs ht σ (fun i => lm (l i) (y i).1) (fun i => rm (r i) (y i).2)
      (fun i => costSign (u i) (l i))).trans ?_
    simp only [h, hm, tmul_apply, Finset.prod_mul_distrib]
    rw [← Equiv.prod_comp σ (fun i => R (u i) (y i).2)]
    simp only [hσ]


-- === EllipticRank/Star/Twist/Transfer.lean ===




open Pump Filter


variable {S X Y Z A D : Type} {C : Cut S}
variable {L : Layout S X} {M : Layout S Y} {N : Layout S Z} {O : Layout S D}
variable {F : Fork C L} {v : A → Y → ℚ} {s : D → ℚ}

def many (v : A → Y → ℚ) (n : ℕ) (u : Fin n → A) (y : Fin n → Y) := ∏ i, v (u i) (y i)

def Signal.play (T : Signal C O s A) (v : A → Y → ℚ) :=
  tag s (fun d => v (T.msg d))

private theorem pack (T : Signal C O s A) (v : A → Y → ℚ) (q n : ℕ) (M : Layout S Y) :
    ∃ e : (Fin (q*n) → Y × D) ≃ ((Fin n → Fin q → Y) × (Fin n → Fin q → D)),
      ((M.prod O).pow (q*n)).Local (((M.pow q).pow n).prod ((O.pow q).pow n)) e ∧
        ∀ x, tpow (T.play v) (q*n) x =
          ((T.pow q).pow n).play (many (many v q) n) (e x) := by
  obtain ⟨e,h,g⟩ := repack_mul (M.prod O) (T.play v) q n
  let split : (Fin n → Fin q → Y × D) ≃ ((Fin n → Fin q → Y) × (Fin n → Fin q → D)) :=
    { toFun := fun x => (fun i j => (x i j).1, fun i j => (x i j).2)
      invFun := fun p i j => (p.1 i j,p.2 i j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨e.trans split, fun s _ _ hx => ⟨fun i j => (h s hx i j).1,
    fun i j => (h s hx i j).2⟩, fun x => ?_⟩
  rw [g]
  conv_lhs => simp only [tpow_apply, Signal.play, tag, Finset.prod_mul_distrib]
  rfl

variable [Fintype S] [Fintype X]

private theorem decode [Fintype D] {t : X → ℚ}
    (P : Stage F t M v) (T : Signal C O s A)
    {n : ℕ} (m : Menu P.jump n) (prec : ℕ) :
    Approx prec (P.height * n) n
      ((M.pow n).prod (O.pow n)) ((T.pow n).play (many v n))
      ((L.pow n).prod (O.pow n)) (twist F t ((T.pow n).map m.perm)) := by
  let out (d) := many v n ((T.pow n).msg d)
  let src d x := tpow t n (F.rotate (m.perm ((T.pow n).msg d)) x)
  let K (a : m.Code) (p : ((Fin n → Y) × (Fin n → X)) × (Fin n → D)) :=
    ∏ i, P.sign (((T.pow n).msg p.2) i) (m.left a i) *
      P.mat (m.left a i) (m.right a i) (p.1.1 i,p.1.2 i)
  refine route (t := out) (u := src) (T.pow n).bit C.root
    (fun (_ : Unit) d => m.pick ((T.pow n).msg d))
    (fun _ _ _ h => congrArg m.pick ((T.pow n).at_root _ _ h))
    (fun _ => K) ?_ ?_ ?_
  · intro _ a
    unfold K
    apply pure_prod
    intro i
    rw [← zero_add P.height]
    apply Mod.Pure.mul
    · refine pure_at (s := C.root) ?_ (fun _ => P.sign_small ..)
      intro p p' h
      dsimp only
      rw [(T.pow n).at_root _ _ h.2]
    · exact (P.pure (m.left a i) (m.right a i)).pull
        (M := ((M.pow n).prod (L.pow n)).prod (O.pow n)) (a := fun p => (p.1.1 i,p.1.2 i))
        (fun _ _ _ h => ⟨h.1.1 i,h.1.2 i⟩)
  · simpa using m.small
  · intro d _ y
    simp only [K, src, tpow_apply, ← Finset.prod_mul_distrib, Fintype.sum_unique]
    rw [P.run n ((T.pow n).msg d) _ _ _ (m.symbol _) (m.pair _)]
    exact sub_self (out d y) ▸ Error.zero

variable [Fintype D] [Fintype Z]

private theorem slot [Fintype A] {t : X → ℚ} {u : Z → ℤ} {prec0 : ℕ}
    (P : Stage F t M v) (T : Signal C O s A)
    (G : Fork C N) (fix : G.Fixed (fun i => (u i : ℚ)))
    (Q : Book L t N u prec0) (hu : ∃ i, u i = 1)
    {size prec : ℕ} (hc : Fintype.card X * Fintype.card D ≤ 2 ^ size)
    (hp : prec + 1 + size + (P.height * Fintype.card S + 1) ≤ prec0) :
    ∃ k l, 0 < l ∧ ∀ᶠ b : ℕ in atTop,
      let n := l*b
      Approx (prec*n) (k*n) (n + 2*(Q.bits*n))
        ((M.pow n).prod (O.pow n)) ((T.pow n).play (many v n))
        ((N.pow n).prod (O.pow n)) (tmul (tpow (fun i => (u i : ℚ)) n) (tpow s n)) := by
  obtain ⟨l,hl,hm⟩ := batch P.jump
  obtain ⟨k,hk⟩ := shift Q hu F G fix
  refine ⟨P.height+k+size,l,hl,?_⟩
  filter_upwards [hm, eventually_gt_atTop 0] with b hm hb
  obtain ⟨m⟩ := hm
  intro n
  have hn : 0 < n := Nat.mul_pos hl hb
  let : Nonempty S := ⟨C.root⟩
  rw [add_mul, add_mul]
  refine (decode P T m _).trans ((hk n _).mono ?_ le_rfl le_rfl) ?_
  · refine le_trans ?_ (Nat.mul_le_mul_right n hp)
    simp only [add_mul]
    rw [mul_right_comm P.height n]
    omega
  · rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      ← mul_pow, pow_mul _ size]
    exact Nat.pow_le_pow_left hc _

theorem transfer [Fintype A] [Finite Y] {t : X → ℚ} {u : Z → ℚ}
    (cmp : Comparison L t N u) (ht : ∀ x, Whole (t x)) (hu : ∀ z, Whole (u z))
    (unit : ∃ z, u z = 1)
    (P : Stage F t M v) (hv : ∀ a y, Whole (v a y))
    (T : Signal C O s A) (hs : ∃ d, s d = 1)
    (G : Fork C N) (fix : G.Fixed u) :
    Comparison (M.prod O) (T.play v) (N.prod O) (tmul u s) := by
  let : Nonempty S := ⟨C.root⟩
  have sw d : Whole (s d) := by simpa using (T.bit d).whole
  have un : ∃ z, tmul u s z = 1 := by
    obtain ⟨z,hz⟩ := unit
    obtain ⟨d,hd⟩ := hs
    exact ⟨(z,d), by simp [hz,hd]⟩
  refine Comparison.of_blocks (fun p => (hv _ _).mul (sw _)) un ?_
  obtain ⟨t',rfl⟩ : ∃ t' : X → ℤ, t = fun x => (t' x : ℚ) := by
    choose t' e using ht
    exact ⟨t',funext e⟩
  obtain ⟨u',rfl⟩ : ∃ u' : Z → ℤ, u = fun z => (u' z : ℚ) := by
    choose u' e using hu
    exact ⟨u',funext e⟩
  intro c hc
  let D₀ := Fintype.card X + Fintype.card D
  let r := c + 1 + D₀ + (P.height * Fintype.card S + 1)
  obtain ⟨q,hq,Q,hQ⟩ := ((eventually_ge_atTop (2*c)).and (punch cmp r (4*c))).exists
  have pq : 0 < q := by omega
  have uq : ∃ z, tpow u' q z = 1 := by
    obtain ⟨z,hz⟩ := unit
    change (u' z : ℚ) = 1 at hz
    norm_cast at hz
    exact ⟨fun _ => z, by simp [hz]⟩
  have size : Fintype.card (Fin q → X) * Fintype.card (Fin q → D) ≤ 2 ^ (D₀*q) := by
    rw [show D₀*q = Fintype.card X*q + Fintype.card D*q from add_mul .., pow_add]
    exact Nat.mul_le_mul (card_words _ _) (card_words _ _)
  have hp : c*q + 1 + D₀*q + (P.height*q * Fintype.card S + 1) ≤ r*q := by
    simp only [r,add_mul, mul_right_comm P.height q]
    omega
  obtain ⟨k,l,hl,batch⟩ := slot (P.pow q) (T.pow q) (G.pow q)
    (u := tpow u' q) (by rw [cast_tpow]; exact fix.pow q) Q uq size hp
  refine ⟨k,q*l,mul_pos pq hl,?_⟩
  filter_upwards [batch] with b hb
  let n := l*b
  dsimp only at hb
  rw [cast_tpow] at hb
  rw [mul_assoc q]
  obtain ⟨e,he,e₁⟩ := pack T v q n M
  obtain ⟨f,hf,f₁⟩ := pack T (fun _ => fun z => (u' z : ℚ)) q n N
  refine (hb.pull_eq (u' := tpow (tmul (fun z => (u' z : ℚ)) s) (q*n)) e he f hf e₁ f₁).mono
    (by rw [mul_assoc]) ?_ ?_
  · exact Nat.mul_le_mul_left k (Nat.le_mul_of_pos_left n pq)
  · apply (Nat.le_div_iff_mul_le hc).mpr
    change (n + 2*(Q.bits*n))*c ≤ q*n
    have h : c + 2*(c*Q.bits) ≤ q := by
      rw [mul_assoc] at hQ
      omega
    rw [show (n + 2*(Q.bits*n))*c = (c + 2*(c*Q.bits))*n by ring]
    exact Nat.mul_le_mul_right n h


-- === EllipticRank/Star/Twist/Match.lean ===





variable {S X Y I A D : Type} {C : Cut S} {L : Layout S X} {M : Layout S Y} {a b : S}

private theorem diag {p : I → A} (h : shared I A ℚ p ≠ 0) (i j : I) : p i = p j := by
  unfold shared at h
  split at h
  · rename_i e
    exact e i j
  exact (h rfl).elim

private def pairSignal (f : I → S) (cover : C.wall ⊆ Set.range f) (A : Type) :
    Signal C ((Layout.shared f A).prod (Layout.shared f A))
      (tmul (shared I A ℚ) (shared I A ℚ)) (A × A) where
  read _ hs z := (z.1 (cover hs).choose, z.2 (cover hs).choose)
  at_site _ hs _ _ h :=
    Prod.ext (h.1 _ (cover hs).choose_spec.symm) (h.2 _ (cover hs).choose_spec.symm)
  agree _ _ _ h :=
    Prod.ext (diag (left_ne_zero_of_mul h) _ _) (diag (right_ne_zero_of_mul h) _ _)
  bit z := by
    have g x : Mod.Small 0 (shared I A ℚ x) := by
      unfold shared
      split
      · exact Mod.Small.one
      · exact Mod.Small.zero
    exact (g z.1).mul (g z.2)

theorem match_cv [Fintype S] [Fintype X] [Fintype Y] [Fintype A] [Nonempty A]
    [Fintype I] [Nonempty I] [Fintype D]
    {t : X → ℚ} {u : Y → ℚ}
    (ha : a ∉ C.right) (hb : b ∉ C.left)
    (f : I → S) (cover : C.wall ⊆ Set.range f)
    (cmp : Comparison (L.prod (Layout.wire a b (D ⊕ D))) (tmul t (wire _ ℚ)) M u)
    (F : Fork C L) (G : Fork C M) (ht : F.Fixed t) (hu : G.Fixed u)
    (wt : ∀ x, Whole (t x)) (wu : ∀ y, Whole (u y)) (unit : ∃ y, u y = 1)
    (v : A → D → ℚ) (hv : ∀ i d, Whole (v i d)) :
    Comparison
      (L.prod ((cvLay f a A D).prod (cvLay f b A D)))
      (tmul t (tmul (cv I v) (cv I v)))
      (M.prod ((Layout.shared f A).prod (Layout.shared f A)))
      (tmul u (tmul (shared I A ℚ) (shared I A ℚ))) := by
  classical
  obtain ⟨P⟩ := wireStage (fun i : A × A => v i.1) (fun i => v i.2)
    ha hb (fun _ _ => hv _ _) (fun _ _ => hv _ _)
  have hw d : Whole (wire (D ⊕ D) ℚ d) := by
    unfold wire; split
    · exact Whole.one
    · exact Whole.zero
  let c : I → A := fun _ => Classical.ofNonempty
  let T := pairSignal f cover A
  let payload (i : A × A) := tmul t (tmul (v i.1) (v i.2))
  have g := transfer cmp (fun x => (wt _).mul (hw _)) wu unit
    (P.carry F t ht) (fun i y => (wt _).mul ((hv _ _).mul (hv _ _))) T
    ⟨(c,c), by simp [c,shared]⟩ G hu
  let : Nonempty S := ⟨C.root⟩
  refine Comparison.trans (Comparison.of_res ?_) g
  let r (p : X × (((I → A) × D) × ((I → A) × D))) :=
    ((p.1,p.2.1.2,p.2.2.2),p.2.1.1,p.2.2.1)
  have e : tmul t (tmul (cv I v) (cv I v)) = fun p => T.play payload (r p) := by
    funext p
    simp only [r,T,Signal.play,tag,payload,tmul_apply,Signal.msg,pairSignal,
      cv_eq _ _ (cover C.on_wall).choose]
    ring
  rw [e]
  exact Layout.res_pull (T.play payload) (f := r)
    (fun _ _ _ h => ⟨⟨h.1,h.2.1.2,h.2.2.2⟩,h.2.1.1,h.2.2.1⟩)


end Conjectures.Bsd.SgCloneCompactV1.Twist
