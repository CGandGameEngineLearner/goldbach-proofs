-- Adapted from community proof Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.CellBridge.
-- Source revision afe1fd20889241f6745a09889971c369bf0420c9, original SHA256 0c53ae87da3ad506d3231ef8637675e271756d3155f1d09111f38b268ecccb83.
-- Adjusted import paths for the LiuV4 assembly.
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.LaurentNorm
import Conjectures.LanglandsBridges.V4UnramifiedModelPolynomialAutomorphism.CellComparison
import Conjectures.LanglandsBridgesLiu.Assembly.Compat.V4UnramifiedModelPolynomialAutomorphism.TorusLiftE

namespace V4UMPA
noncomputable section
open MvPolynomial IsLocalRing

/-- Variables for a length-`M` word of `torUnit * ∏_a U_a(x) * ∏_a V_a(y)`. -/
abbrev WordVar (r K M : ℕ) := Fin (M * r) ⊕ Fin (M * r) ⊕ (Fin M × Bool × Fin K)

/-- Split `Fin (M * r)` into `(step j, torus coord l)`. -/
def wordFinEquiv (r M : ℕ) : Fin (M * r) ≃ Fin M × Fin r :=
  finProdFinEquiv.symm

/-- Evaluate a polynomial matrix unit at a ring element via `φ : R →+* S`. -/
def evalPolyUnit {R S : Type} [CommRing R] [CommRing S] {m : ℕ}
    (φ : R →+* S) (u : (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (x : S) :
    (Matrix (Fin m) (Fin m) S)ˣ :=
  Units.map ((Polynomial.eval₂RingHom φ x).mapMatrix.toMonoidHom) u

lemma map_evalPolyUnit {R S T : Type} [CommRing R] [CommRing S] [CommRing T] {m : ℕ}
    (φ : R →+* S) (ψ : S →+* T) (u : (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (x : S) :
    Units.map (ψ.mapMatrix.toMonoidHom) (evalPolyUnit φ u x) =
      evalPolyUnit (ψ.comp φ) u (ψ x) := by
  apply Units.ext; ext i j
  change ψ (Polynomial.eval₂ φ x (u.val i j)) = Polynomial.eval₂ (ψ.comp φ) (ψ x) (u.val i j)
  exact Polynomial.hom_eval₂ (u.val i j) φ ψ x

/-- Product of a list of units in a matrix ring over `MvPolynomial σ R`, evaluated into `S`. -/
private def foldUnitsMul {M : Type} [Monoid M] {α : Type} (l : List α) (f : α → M) : M :=
  l.foldl (fun acc a => acc * f a) 1

private lemma map_foldUnitsMul {M N : Type} [Monoid M] [Monoid N] (φ : M →* N)
    {α : Type} (l : List α) (f : α → M) :
    φ (foldUnitsMul l f) = foldUnitsMul l (fun a => φ (f a)) := by
  unfold foldUnitsMul
  suffices ∀ (acc : M), φ (l.foldl (fun x a => x * f a) acc) =
      l.foldl (fun x a => x * φ (f a)) (φ acc) by
    simpa [map_one] using this 1
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, ← map_mul]
    exact ih (acc * f a)

private lemma foldUnitsMul_eq_one {M : Type} [Monoid M] {α : Type} (l : List α) (f : α → M)
    (h : ∀ a ∈ l, f a = 1) : foldUnitsMul l f = 1 := by
  unfold foldUnitsMul
  suffices ∀ (acc : M), l.foldl (fun x a => x * f a) acc = acc by exact this 1
  induction l with
  | nil => intro acc; rfl
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, h a (List.mem_cons_self ..), mul_one]
    exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) acc

private lemma foldUnitsMul_single {M : Type} [Monoid M] {α : Type} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (f : α → M) (a₀ : α) (ha₀ : a₀ ∈ l)
    (h : ∀ a ∈ l, a ≠ a₀ → f a = 1) : foldUnitsMul l f = f a₀ := by
  unfold foldUnitsMul
  suffices ∀ (acc : M), l.foldl (fun x a => x * f a) acc = acc * f a₀ by
    simpa using this 1
  induction l with
  | nil => cases ha₀
  | cons a l ih =>
    intro acc
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp ha₀ with rfl | hmem
    · simp only [List.foldl_cons]
      have hrest : ∀ (acc' : M), l.foldl (fun x b => x * f b) acc' = acc' := by
        intro acc'
        have h1 : ∀ (l' : List α) (x : M), (∀ b ∈ l', f b = 1) → l'.foldl (fun y b => y * f b) x = x := by
          intro l'; induction l' with
          | nil => intro x _; rfl
          | cons b l' ih' => intro x hb; simp only [List.foldl_cons, hb b (List.mem_cons_self ..), mul_one]
                             exact ih' x (fun c hc => hb c (List.mem_cons_of_mem _ hc))
        exact h1 l acc' (fun b hb => h b (List.mem_cons_of_mem _ hb) (fun h0 => hl.1 (h0 ▸ hb)))
      exact hrest (acc * f a₀)
    · have hne : a ≠ a₀ := fun h0 => hl.1 (h0 ▸ hmem)
      simp only [List.foldl_cons, h a (List.mem_cons_self ..) hne, mul_one]
      exact ih hl.2 hmem (fun b hb hneb => h b (List.mem_cons_of_mem _ hb) hneb) acc

private lemma foldUnitsMul_append {M : Type} [Monoid M] {α : Type}
    (l₁ l₂ : List α) (f : α → M) :
    foldUnitsMul (l₁ ++ l₂) f = foldUnitsMul l₁ f * foldUnitsMul l₂ f := by
  unfold foldUnitsMul
  rw [List.foldl_append]
  suffices ∀ (acc : M), l₂.foldl (fun x a => x * f a) acc = acc * l₂.foldl (fun x a => x * f a) 1 by
    exact this _
  induction l₂ with
  | nil => intro acc; simp
  | cons a l₂ ih =>
    intro acc
    simp only [List.foldl_cons, one_mul]
    rw [ih (acc * f a), ih (f a), mul_assoc]

/-- Pair of matrix polynomials representing `(M, M⁻¹)` on the Laurent locus `t_l * t_l⁻¹ = 1`. -/
structure WordPair (R : Type) [CommRing R] (m r K M : ℕ) where
  val : Matrix (Fin m) (Fin m) (MvPolynomial (WordVar r K M) R)
  inv : Matrix (Fin m) (Fin m) (MvPolynomial (WordVar r K M) R)

lemma WordPair.ext {R : Type} [CommRing R] {m r K M : ℕ}
    {A B : WordPair R m r K M} (h1 : A.val = B.val) (h2 : A.inv = B.inv) : A = B := by
  cases A; cases B; cases h1; cases h2; rfl

def WordPair.mul {R : Type} [CommRing R] {m r K M : ℕ}
    (A B : WordPair R m r K M) : WordPair R m r K M :=
  ⟨A.val * B.val, B.inv * A.inv⟩

def WordPair.one {R : Type} [CommRing R] {m r K M : ℕ} : WordPair R m r K M :=
  ⟨1, 1⟩

def WordPair.map {R S : Type} [CommRing R] [CommRing S] {m r K M : ℕ}
    (φ : R →+* S) (A : WordPair R m r K M) : WordPair S m r K M :=
  ⟨(MvPolynomial.map φ).mapMatrix A.val, (MvPolynomial.map φ).mapMatrix A.inv⟩

def WordPair.pt {R : Type} [CommRing R] {m r K M : ℕ}
    (A : WordPair R m r K M) : Bool × Fin m × Fin m → MvPolynomial (WordVar r K M) R :=
  fun z => if z.1 then A.val z.2.1 z.2.2 else A.inv z.2.1 z.2.2

/-- Polynomial torus pair for step `j`. -/
def torStepPair {R : Type} [CommRing R] {m r K M : ℕ}
    (w : Fin m → Fin r → ℤ) (j : Fin M) : WordPair R m r K M where
  val := Matrix.diagonal fun i =>
    ∏ l : Fin r,
      if 0 ≤ w i l then X (Sum.inl ((wordFinEquiv r M).symm (j, l))) ^ (w i l).toNat
      else X (Sum.inr (Sum.inl ((wordFinEquiv r M).symm (j, l)))) ^ (-w i l).toNat
  inv := Matrix.diagonal fun i =>
    ∏ l : Fin r,
      if 0 ≤ w i l then X (Sum.inr (Sum.inl ((wordFinEquiv r M).symm (j, l)))) ^ (w i l).toNat
      else X (Sum.inl ((wordFinEquiv r M).symm (j, l))) ^ (-w i l).toNat

/-- Single-step polynomial pair `torUnit_j * ∏_a U_a(x_{j,false,a}) * ∏_a V_a(x_{j,true,a})`. -/
def stepPair {R : Type} [CommRing R] {m r K M : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ)
    (j : Fin M) : WordPair R m r K M :=
  let uP : Fin K → WordPair R m r K M := fun a =>
    let ev := Polynomial.eval₂RingHom C (X (Sum.inr (Sum.inr (j, false, a))))
    ⟨ev.mapMatrix (U a).val, ev.mapMatrix (U a).inv⟩
  let vP : Fin K → WordPair R m r K M := fun a =>
    let ev := Polynomial.eval₂RingHom C (X (Sum.inr (Sum.inr (j, true, a))))
    ⟨ev.mapMatrix (V a).val, ev.mapMatrix (V a).inv⟩
  let us := (List.finRange K).foldl (fun acc a => acc.mul (uP a)) WordPair.one
  let vs := (List.finRange K).foldl (fun acc a => acc.mul (vP a)) WordPair.one
  (torStepPair w j).mul (us.mul vs)

/-- Length-`M` word polynomial pair. -/
def wordPair {R : Type} [CommRing R] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ) : WordPair R m r K M :=
  (List.finRange M).foldl (fun acc j => acc.mul (stepPair w U V j)) WordPair.one

/-- Length-`M` word evaluated into a group of matrix units over `S`. -/
def wordGroup {R S : Type} [CommRing R] [Field S] {m r K : ℕ}
    (φ : R →+* S) (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ)
    (t : Fin (M * r) → Sˣ) (a : Fin M × Bool × Fin K → S) : (Matrix (Fin m) (Fin m) S)ˣ :=
  let step : Fin M → (Matrix (Fin m) (Fin m) S)ˣ := fun j =>
    let tj := torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))
    let us := foldUnitsMul (List.finRange K) fun k => evalPolyUnit φ (U k) (a (j, false, k))
    let vs := foldUnitsMul (List.finRange K) fun k => evalPolyUnit φ (V k) (a (j, true, k))
    tj * (us * vs)
  foldUnitsMul (List.finRange M) step

lemma map_torStepPair {R S : Type} [CommRing R] [CommRing S] {m r K M : ℕ}
    (φ : R →+* S) (w : Fin m → Fin r → ℤ) (j : Fin M) :
    (torStepPair (K := K) (M := M) w j).map φ = torStepPair w j := by
  unfold torStepPair WordPair.map
  apply WordPair.ext <;> (
    apply Matrix.ext; intro i j'
    by_cases h : i = j'
    · subst h
      change (MvPolynomial.map φ) (Matrix.diagonal _ i i) = Matrix.diagonal _ i i
      simp only [Matrix.diagonal_apply_eq, map_prod]
      refine Finset.prod_congr rfl fun l _ => by split_ifs <;> simp
    · change (MvPolynomial.map φ) (Matrix.diagonal _ i j') = Matrix.diagonal _ i j'
      simp [Matrix.diagonal_apply_ne _ h])

lemma map_stepPair {R S : Type} [CommRing R] [CommRing S] {m r K M : ℕ}
    (φ : R →+* S) (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (j : Fin M) :
    (stepPair w U V j).map φ =
      stepPair w (fun k => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (U k))
                 (fun k => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (V k)) j := by
  have hmul : ∀ A B : WordPair R m r K M, (A.mul B).map φ = (A.map φ).mul (B.map φ) := fun A B => by
    unfold WordPair.mul WordPair.map; simp [map_mul]
  have hone : (WordPair.one : WordPair R m r K M).map φ = WordPair.one := by
    unfold WordPair.one WordPair.map; simp
  have hev : ∀ (P : Matrix (Fin m) (Fin m) (Polynomial R)) (x : WordVar r K M),
      (MvPolynomial.map φ).mapMatrix ((Polynomial.eval₂RingHom C (X x)).mapMatrix P) =
        (Polynomial.eval₂RingHom C (X x)).mapMatrix ((Polynomial.mapRingHom φ).mapMatrix P) := fun P x => by
    apply Matrix.ext; intro i j'
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Polynomial.coe_eval₂RingHom, Polynomial.coe_mapRingHom]
    have h1 := Polynomial.hom_eval₂ (P i j') (C : R →+* MvPolynomial (WordVar r K M) R) (MvPolynomial.map φ) (X x)
    have h2 : (MvPolynomial.map φ).comp (C : R →+* MvPolynomial (WordVar r K M) R) = C.comp φ :=
      RingHom.ext fun c => map_C φ c
    rw [h2, map_X] at h1
    exact h1.trans (Polynomial.eval₂_map (f := φ) (g := C) (x := X x)).symm
  have hfold : ∀ (l : List (Fin K)) (g : Fin K → WordPair R m r K M) (acc : WordPair R m r K M),
      (l.foldl (fun x k => x.mul (g k)) acc).map φ =
        l.foldl (fun x k => x.mul ((g k).map φ)) (acc.map φ) := fun l g acc => by
    induction l generalizing acc with
    | nil => rfl
    | cons k l ih => simp only [List.foldl_cons]; rw [← hmul]; exact ih (acc.mul (g k))
  unfold stepPair
  rw [hmul, hmul, map_torStepPair, hfold, hfold, hone]
  have hu : (fun k : Fin K => WordPair.map φ
      (let ev := Polynomial.eval₂RingHom (C : R →+* MvPolynomial (WordVar r K M) R)
        (X (Sum.inr (Sum.inr (j, false, k))));
       WordPair.mk (ev.mapMatrix (U k).val) (ev.mapMatrix (U k).inv))) =
      fun k : Fin K =>
      let ev := Polynomial.eval₂RingHom (C : S →+* MvPolynomial (WordVar r K M) S)
        (X (Sum.inr (Sum.inr (j, false, k))));
      WordPair.mk (ev.mapMatrix (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (U k)).val)
                  (ev.mapMatrix (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (U k)).inv) :=
    funext fun k => WordPair.ext (hev (U k).val _) (hev (U k).inv _)
  have hv : (fun k : Fin K => WordPair.map φ
      (let ev := Polynomial.eval₂RingHom (C : R →+* MvPolynomial (WordVar r K M) R)
        (X (Sum.inr (Sum.inr (j, true, k))));
       WordPair.mk (ev.mapMatrix (V k).val) (ev.mapMatrix (V k).inv))) =
      fun k : Fin K =>
      let ev := Polynomial.eval₂RingHom (C : S →+* MvPolynomial (WordVar r K M) S)
        (X (Sum.inr (Sum.inr (j, true, k))));
      WordPair.mk (ev.mapMatrix (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (V k)).val)
                  (ev.mapMatrix (Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (V k)).inv) :=
    funext fun k => WordPair.ext (hev (V k).val _) (hev (V k).inv _)
  exact congrArg (torStepPair w j).mul
    (congrArg₂ WordPair.mul
      (congrArg (fun g => (List.finRange K).foldl (fun x k => x.mul (g k)) WordPair.one) hu)
      (congrArg (fun g => (List.finRange K).foldl (fun x k => x.mul (g k)) WordPair.one) hv))

lemma map_wordPair {R S : Type} [CommRing R] [CommRing S] {m r K : ℕ}
    (φ : R →+* S) (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ) :
    (wordPair w U V M).map φ =
      wordPair w (fun k => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (U k))
                 (fun k => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (V k)) M := by
  have hmul : ∀ A B : WordPair R m r K M, (A.mul B).map φ = (A.map φ).mul (B.map φ) := fun A B => by
    unfold WordPair.mul WordPair.map; simp [map_mul]
  have hone : (WordPair.one : WordPair R m r K M).map φ = WordPair.one := by
    unfold WordPair.one WordPair.map; simp
  have hfold : ∀ (l : List (Fin M)) (g : Fin M → WordPair R m r K M) (acc : WordPair R m r K M),
      (l.foldl (fun x k => x.mul (g k)) acc).map φ =
        l.foldl (fun x k => x.mul ((g k).map φ)) (acc.map φ) := fun l g acc => by
    induction l generalizing acc with
    | nil => rfl
    | cons k l ih => simp only [List.foldl_cons]; rw [← hmul]; exact ih (acc.mul (g k))
  unfold wordPair; rw [hfold, hone]
  have hstep_eq : (fun k : Fin M => (stepPair (M := M) w U V k).map φ) =
      fun k : Fin M => stepPair (M := M) w
        (fun a => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (U a))
        (fun a => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (V a)) k :=
    funext (map_stepPair φ w U V)
  exact congrArg (fun g => (List.finRange M).foldl (fun x k => x.mul (g k)) WordPair.one) hstep_eq

private def evalWordPair {R S : Type} [CommRing R] [Field S] {m r K M : ℕ}
    (φ : R →+* S) (t : Fin (M * r) → Sˣ) (a : Fin M × Bool × Fin K → S)
    (A : WordPair R m r K M) : Matrix (Fin m) (Fin m) S × Matrix (Fin m) (Fin m) S :=
  ((eval₂Hom φ (laurentPt t a)).mapMatrix A.val, (eval₂Hom φ (laurentPt t a)).mapMatrix A.inv)

lemma eval_wordPair {R S : Type} [CommRing R] [Field S] {m r K : ℕ}
    (φ : R →+* S) (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ)
    (t : Fin (M * r) → Sˣ) (a : Fin M × Bool × Fin K → S) (z : Bool × Fin m × Fin m) :
    eval₂ φ (laurentPt t a) ((wordPair w U V M).pt z) =
      matPt (wordGroup φ w U V M t a) z := by
  let ev := eval₂Hom φ (laurentPt t a)
  have hunit_mul : ∀ (A B : WordPair R m r K M) (u v : (Matrix (Fin m) (Fin m) S)ˣ),
      evalWordPair φ t a A = (u.val, u.inv) →
      evalWordPair φ t a B = (v.val, v.inv) →
      evalWordPair φ t a (A.mul B) = ((u * v).val, (u * v).inv) := fun A B u v hA hB => by
    have hAv : ev.mapMatrix A.val = u.val := (Prod.mk.inj hA).1
    have hAi : ev.mapMatrix A.inv = u.inv := (Prod.mk.inj hA).2
    have hBv : ev.mapMatrix B.val = v.val := (Prod.mk.inj hB).1
    have hBi : ev.mapMatrix B.inv = v.inv := (Prod.mk.inj hB).2
    exact Prod.ext (by change ev.mapMatrix (A.val * B.val) = _; rw [map_mul, hAv, hBv]; rfl)
                   (by change ev.mapMatrix (B.inv * A.inv) = _; rw [map_mul, hBi, hAi]; rfl)
  have hunit_one : evalWordPair (m := m) (r := r) (K := K) (M := M) φ t a WordPair.one = (1, 1) := by
    unfold evalWordPair WordPair.one; simp
  have htor : ∀ j : Fin M,
      evalWordPair φ t a (torStepPair (K := K) w j) =
        ((torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))).val,
         (torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))).inv) := fun j => by
    have hdiag_v : ∀ i, ev (∏ l : Fin r,
        if 0 ≤ w i l then X (Sum.inl ((wordFinEquiv r M).symm (j, l))) ^ (w i l).toNat
        else X (Sum.inr (Sum.inl ((wordFinEquiv r M).symm (j, l)))) ^ (-w i l).toNat) =
        ((∏ l : Fin r, (t ((wordFinEquiv r M).symm (j, l))) ^ w i l : Sˣ) : S) := fun i => by
      rw [map_prod]
      change _ = Units.coeHom S (∏ l : Fin r, (t ((wordFinEquiv r M).symm (j, l))) ^ w i l)
      rw [map_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs with hnn
      · simp only [map_pow, ev, coe_eval₂Hom, eval₂_X, laurentPt, Sum.elim_inl, Sum.elim_inr,
          Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
      · simp only [map_pow, ev, coe_eval₂Hom, eval₂_X, laurentPt, Sum.elim_inl, Sum.elim_inr,
          Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
        rw [← zpow_natCast, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
        congr 1; omega
    have hdiag_i : ∀ i, ev (∏ l : Fin r,
        if 0 ≤ w i l then X (Sum.inr (Sum.inl ((wordFinEquiv r M).symm (j, l)))) ^ (w i l).toNat
        else X (Sum.inl ((wordFinEquiv r M).symm (j, l))) ^ (-w i l).toNat) =
        ((∏ l : Fin r, (t ((wordFinEquiv r M).symm (j, l))) ^ (-w i l) : Sˣ) : S) := fun i => by
      rw [map_prod]
      change _ = Units.coeHom S (∏ l : Fin r, (t ((wordFinEquiv r M).symm (j, l))) ^ (-w i l))
      rw [map_prod]
      refine Finset.prod_congr rfl fun l _ => ?_
      split_ifs with hnn
      · simp only [map_pow, ev, coe_eval₂Hom, eval₂_X, laurentPt, Sum.elim_inl, Sum.elim_inr,
          Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
        rw [← zpow_natCast, Units.val_inv_eq_inv_val, inv_zpow, ← zpow_neg]
        congr 1; omega
      · simp only [map_pow, ev, coe_eval₂Hom, eval₂_X, laurentPt, Sum.elim_inl, Sum.elim_inr,
          Units.coeHom_apply, Units.val_zpow_eq_zpow_val]
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    have hinv_eq : (torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))).inv =
        Matrix.diagonal fun i => ((∏ l : Fin r, (t ((wordFinEquiv r M).symm (j, l))) ^ (-w i l) : Sˣ) : S) := by
      have hm : (Matrix.diagonal fun i => ((∏ l : Fin r, (t ((wordFinEquiv r M).symm (j, l))) ^ (-w i l) : Sˣ) : S)) *
          (torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))).val = 1 := by
        change Matrix.diagonal _ * Matrix.diagonal _ = 1
        rw [Matrix.diagonal_mul_diagonal]
        ext u v; by_cases huv : u = v
        · subst huv; simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
          change Units.coeHom S ((∏ l, _) * (∏ l, _)) = 1
          rw [← Finset.prod_mul_distrib]
          simp [← zpow_add]
        · simp [Matrix.diagonal_apply_ne _ huv, Matrix.one_apply_ne huv]
      have hm2 := congrArg (· * (torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))).inv) hm
      simpa [Matrix.mul_assoc, (torUnit w _).mul_inv] using hm2.symm
    unfold evalWordPair torStepPair
    exact Prod.ext
      (Matrix.ext fun i j' => by
        by_cases h : i = j'
        · subst h; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, torUnit, diagUnit, Matrix.diagonal_apply_eq]
          exact hdiag_v i
        · simp [Matrix.diagonal_apply_ne _ h, torUnit, diagUnit])
      (Matrix.ext fun i j' => by
        rw [hinv_eq]
        by_cases h : i = j'
        · subst h; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.diagonal_apply_eq]
          exact hdiag_i i
        · simp [Matrix.diagonal_apply_ne _ h])
  have hpoly : ∀ (W : (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (x : Fin M × Bool × Fin K),
      evalWordPair φ t a ⟨(Polynomial.eval₂RingHom C (X (Sum.inr (Sum.inr x)))).mapMatrix W.val,
                          (Polynomial.eval₂RingHom C (X (Sum.inr (Sum.inr x)))).mapMatrix W.inv⟩ =
        ((evalPolyUnit φ W (a x)).val, (evalPolyUnit φ W (a x)).inv) := fun W x => by
    have h1 : ∀ P : Polynomial R,
        ev (Polynomial.eval₂ C (X (Sum.inr (Sum.inr x))) P) = Polynomial.eval₂ φ (a x) P := fun P => by
      have h := Polynomial.hom_eval₂ P C ev (X (Sum.inr (Sum.inr x)))
      have hc : ev.comp C = φ := RingHom.ext fun c => by simp [ev]
      rwa [hc, show ev (X (Sum.inr (Sum.inr x))) = a x by simp [ev, laurentPt]] at h
    unfold evalWordPair evalPolyUnit
    exact Prod.ext (Matrix.ext fun i j' => h1 (W.val i j')) (Matrix.ext fun i j' => h1 (W.inv i j'))
  have hfold_eq : ∀ {α : Type} (l : List α) (gP : α → WordPair R m r K M)
      (gU : α → (Matrix (Fin m) (Fin m) S)ˣ),
      (∀ x ∈ l, evalWordPair φ t a (gP x) = ((gU x).val, (gU x).inv)) →
      ∀ (accP : WordPair R m r K M) (accU : (Matrix (Fin m) (Fin m) S)ˣ),
      evalWordPair φ t a accP = (accU.val, accU.inv) →
      evalWordPair φ t a (l.foldl (fun p x => p.mul (gP x)) accP) =
        ((l.foldl (fun u x => u * gU x) accU).val, (l.foldl (fun u x => u * gU x) accU).inv) := by
    intro α l gP gU hg
    induction l with
    | nil => intro accP accU h; exact h
    | cons x l ih =>
      intro accP accU h
      simp only [List.foldl_cons]
      exact ih (fun y hy => hg y (List.mem_cons_of_mem _ hy)) _ _
        (hunit_mul _ _ _ _ h (hg x (List.mem_cons_self ..)))
  have hstep : ∀ j : Fin M,
      evalWordPair φ t a (stepPair w U V j) =
        (((torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))) *
          ((foldUnitsMul (List.finRange K) fun k => evalPolyUnit φ (U k) (a (j, false, k))) *
           (foldUnitsMul (List.finRange K) fun k => evalPolyUnit φ (V k) (a (j, true, k))))).val,
         ((torUnit w (fun l => t ((wordFinEquiv r M).symm (j, l)))) *
          ((foldUnitsMul (List.finRange K) fun k => evalPolyUnit φ (U k) (a (j, false, k))) *
           (foldUnitsMul (List.finRange K) fun k => evalPolyUnit φ (V k) (a (j, true, k))))).inv) := fun j => by
    unfold stepPair foldUnitsMul
    exact hunit_mul _ _ _ _ (htor j)
      (hunit_mul _ _ _ _
        (hfold_eq _ _ _ (fun k _ => hpoly (U k) (j, false, k)) _ 1 hunit_one)
        (hfold_eq _ _ _ (fun k _ => hpoly (V k) (j, true, k)) _ 1 hunit_one))
  have hall := hfold_eq (List.finRange M) (stepPair w U V) _ (fun j _ => hstep j) _ 1 hunit_one
  rcases z with ⟨bl, i, j'⟩
  cases bl
  · exact congrArg (fun M : Matrix (Fin m) (Fin m) S => M i j') (Prod.mk.inj hall).2
  · exact congrArg (fun M : Matrix (Fin m) (Fin m) S => M i j') (Prod.mk.inj hall).1

/-- Cleared word-evaluation linear map `R[Z m] → R[WordVar r K M]`. -/
def clrWord {R : Type} [CommRing R] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ)
    (p : MvPolynomial (Bool × Fin m × Fin m) R) : MvPolynomial (WordVar r K M) R :=
  normTS (eval₂ C (wordPair w U V M).pt p)

lemma clrWord_add {R : Type} [CommRing R] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ)
    (p q : MvPolynomial (Bool × Fin m × Fin m) R) :
    clrWord w U V M (p + q) = clrWord w U V M p + clrWord w U V M q := by
  unfold clrWord; rw [eval₂_add, normTS_add]

lemma clrWord_smul {R : Type} [CommRing R] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ)
    (c : R) (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    clrWord w U V M (C c * p) = C c * clrWord w U V M p := by
  unfold clrWord; rw [eval₂_mul, eval₂_C, normTS_C_mul]

lemma map_clrWord {R S : Type} [CommRing R] [CommRing S] {m r K : ℕ}
    (φ : R →+* S) (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial R))ˣ) (M : ℕ)
    (p : MvPolynomial (Bool × Fin m × Fin m) R) :
    MvPolynomial.map φ (clrWord w U V M p) =
      clrWord w (fun k => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (U k))
                (fun k => Units.map ((Polynomial.mapRingHom φ).mapMatrix.toMonoidHom) (V k)) M
                (MvPolynomial.map φ p) := by
  unfold clrWord
  rw [map_normTS]
  congr 1
  have h := MvPolynomial.hom_eval₂ p (C : R →+* MvPolynomial (WordVar r K M) R) (MvPolynomial.map φ) (wordPair w U V M).pt
  have hc : (MvPolynomial.map φ).comp (C : R →+* MvPolynomial (WordVar r K M) R) = C.comp φ :=
    RingHom.ext fun c => map_C φ c
  rw [hc] at h
  rw [h, eval₂_map]
  refine congrArg (fun f => eval₂ (C.comp φ) f p) (funext fun ⟨bl, i, j⟩ => ?_)
  have hwp := map_wordPair φ w U V M
  cases bl
  · exact congrArg (fun A : WordPair S m r K M => A.inv i j) hwp
  · exact congrArg (fun A : WordPair S m r K M => A.val i j) hwp

lemma clrWord_eq_zero_iff {S : Type} [Field S] [Infinite S] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial S))ˣ) (M : ℕ)
    (p : MvPolynomial (Bool × Fin m × Fin m) S) :
    clrWord w U V M p = 0 ↔
      ∀ (t : Fin (M * r) → Sˣ) (a : Fin M × Bool × Fin K → S),
        eval (matPt (wordGroup (RingHom.id S) w U V M t a)) p = 0 := by
  unfold clrWord
  rw [normTS_eq_zero_iff_eval]
  refine forall₂_congr fun t a => ?_
  have h := MvPolynomial.hom_eval₂ p C (eval₂Hom (RingHom.id S) (laurentPt t a)) (wordPair w U V M).pt
  have hc : (eval₂Hom (RingHom.id S) (laurentPt t a)).comp C = RingHom.id S :=
    RingHom.ext fun c => by simp
  rw [hc] at h
  change eval₂Hom (RingHom.id S) (laurentPt t a) _ = 0 ↔ _
  rw [h]
  have hpt : (fun i => eval₂Hom (RingHom.id S) (laurentPt t a) ((wordPair w U V M).pt i)) =
      matPt (wordGroup (RingHom.id S) w U V M t a) :=
    funext fun z => eval_wordPair (RingHom.id S) w U V M t a z
  change eval₂ (RingHom.id S) _ p = 0 ↔ _
  rw [hpt]; rfl

/-- Vanishing ideal of length-`M` words over an infinite field `S`. -/
def vanWord {S : Type} [Field S] [Infinite S] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial S))ˣ) (M : ℕ) :
    Ideal (MvPolynomial (Bool × Fin m × Fin m) S) :=
  { carrier := {p | clrWord w U V M p = 0}, add_mem' := fun {p q} hp hq => by
      change clrWord w U V M (p + q) = 0; rw [clrWord_add, hp, hq, add_zero]
    zero_mem' := by change clrWord w U V M 0 = 0; unfold clrWord; rw [eval₂_zero, normTS_zero]
    smul_mem' := fun c {p} hp => by
      change clrWord w U V M (c * p) = 0
      have hp' : clrWord w U V M p = 0 := hp
      rw [clrWord_eq_zero_iff] at hp' ⊢
      intro t a; rw [map_mul, hp' t a, mul_zero] }

/-- Shift a `WordVar` monomial by `∏ t_j^{D j}` to eliminate all `t_j⁻¹` variables! -/
private def shiftWord {r K M : ℕ} {S : Type} [CommRing S]
    (D : Fin (M * r) → ℕ) (f : MvPolynomial (WordVar r K M) S) :
    MvPolynomial (Fin (M * r) ⊕ (Fin M × Bool × Fin K)) S :=
  ∑ μ ∈ f.support,
    monomial (Finsupp.equivFunOnFinite.symm fun x =>
      match x with
      | Sum.inl j => D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j))
      | Sum.inr c => μ (Sum.inr (Sum.inr c))) (f.coeff μ)

private lemma eval_shiftWord {r K M : ℕ} {S : Type} [Field S]
    (D : Fin (M * r) → ℕ) (f : MvPolynomial (WordVar r K M) S)
    (hD : ∀ μ ∈ f.support, ∀ j, μ (Sum.inr (Sum.inl j)) ≤ D j)
    (t : Fin (M * r) → Sˣ) (a : Fin M × Bool × Fin K → S) :
    eval (Sum.elim (fun j => (t j : S)) a) (shiftWord D f) =
      (∏ j : Fin (M * r), (t j : S) ^ D j) * eval (laurentPt t a) f := by
  classical
  unfold shiftWord
  rw [map_sum, eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  rw [eval_monomial]
  have h1 : (Finsupp.equivFunOnFinite.symm (fun x =>
      match x with
      | Sum.inl j => D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j))
      | Sum.inr c => μ (Sum.inr (Sum.inr c)))).prod
      (fun x e => Sum.elim (fun j => (t j : S)) a x ^ e) =
      (∏ j : Fin (M * r), (t j : S) ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j)))) *
      (∏ c : Fin M × Bool × Fin K, a c ^ μ (Sum.inr (Sum.inr c))) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type]
    simp [Finsupp.equivFunOnFinite_symm_apply_apply]
  have h2 : μ.prod (fun x e => laurentPt t a x ^ e) =
      (∏ j : Fin (M * r), (t j : S) ^ μ (Sum.inl j)) *
      ((∏ j : Fin (M * r), ((t j : S)⁻¹) ^ μ (Sum.inr (Sum.inl j))) *
       (∏ c : Fin M × Bool × Fin K, a c ^ μ (Sum.inr (Sum.inr c)))) := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [laurentPt]
  rw [h1, show (∏ i, laurentPt t a i ^ μ i) = μ.prod (fun x e => laurentPt t a x ^ e) from
    (Finsupp.prod_fintype _ _ (fun _ => pow_zero _)).symm, h2]
  have h3 : (∏ j : Fin (M * r), (t j : S) ^ (D j + μ (Sum.inl j) - μ (Sum.inr (Sum.inl j)))) =
      (∏ j : Fin (M * r), (t j : S) ^ D j) *
      (∏ j : Fin (M * r), (t j : S) ^ μ (Sum.inl j)) *
      (∏ j : Fin (M * r), ((t j : S)⁻¹) ^ μ (Sum.inr (Sum.inl j))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hle := hD μ hμ j
    have ht0 : (t j : S) ≠ 0 := (t j).ne_zero
    rw [inv_pow]
    field_simp [ht0]
    rw [← pow_add, ← pow_add]
    congr 1; omega
  rw [h3]; ring

private lemma eval_clrWord_eq {S : Type} [Field S] {m r K M : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial S))ˣ)
    (p : MvPolynomial (Bool × Fin m × Fin m) S)
    (t : Fin (M * r) → Sˣ) (a : Fin M × Bool × Fin K → S) :
    eval (laurentPt t a) (clrWord w U V M p) =
      eval (matPt (wordGroup (RingHom.id S) w U V M t a)) p := by
  unfold clrWord; rw [eval_laurentPt_normTS]
  have h := MvPolynomial.hom_eval₂ p C (eval₂Hom (RingHom.id S) (laurentPt t a)) (wordPair w U V M).pt
  have hc : (eval₂Hom (RingHom.id S) (laurentPt t a)).comp C = RingHom.id S :=
    RingHom.ext fun c => by simp
  rw [hc] at h
  change eval₂Hom (RingHom.id S) (laurentPt t a) _ = _
  rw [h]
  change eval₂ (RingHom.id S) _ p = _
  rw [show (fun i => eval₂Hom (RingHom.id S) (laurentPt t a) ((wordPair w U V M).pt i)) =
    matPt (wordGroup (RingHom.id S) w U V M t a) from funext (eval_wordPair (RingHom.id S) w U V M t a)]
  rfl

/-- `vanWord M` is prime over any infinite field `S` (using the shift trick of `LaurentNorm`). -/
lemma vanWord_isPrime {S : Type} [Field S] [Infinite S] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial S))ˣ) (M : ℕ) :
    (vanWord w U V M).IsPrime := by
  classical
  refine ⟨fun h1 => ?_, fun {p q} hpq => ?_⟩
  · have h : (1 : MvPolynomial (Bool × Fin m × Fin m) S) ∈ vanWord w U V M := h1 ▸ Submodule.mem_top
    have := (clrWord_eq_zero_iff w U V M 1).mp h (fun _ => 1) (fun _ => 0)
    simp at this
  · change clrWord w U V M (p * q) = 0 at hpq
    rw [clrWord_eq_zero_iff] at hpq
    let np := clrWord w U V M p
    let nq := clrWord w U V M q
    let D : Fin (M * r) → ℕ := fun j =>
      max (np.support.sup fun μ => μ (Sum.inr (Sum.inl j)))
          (nq.support.sup fun μ => μ (Sum.inr (Sum.inl j)))
    have hDp : ∀ μ ∈ np.support, ∀ j, μ (Sum.inr (Sum.inl j)) ≤ D j := fun μ hμ j =>
      le_trans (Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ) (le_max_left _ _)
    have hDq : ∀ μ ∈ nq.support, ∀ j, μ (Sum.inr (Sum.inl j)) ≤ D j := fun μ hμ j =>
      le_trans (Finset.le_sup (f := fun ν => ν (Sum.inr (Sum.inl j))) hμ) (le_max_right _ _)
    have hzero : ∀ (v : Fin (M * r) ⊕ (Fin M × Bool × Fin K) → S),
        (∀ j, v (Sum.inl j) ≠ 0) → eval v (shiftWord D np * shiftWord D nq) = 0 := fun v hv => by
      let t : Fin (M * r) → Sˣ := fun j => Units.mk0 (v (Sum.inl j)) (hv j)
      let a : Fin M × Bool × Fin K → S := fun c => v (Sum.inr c)
      rw [show v = Sum.elim (fun j => (t j : S)) a from funext fun x => by cases x <;> rfl,
        map_mul, eval_shiftWord D np hDp t a, eval_shiftWord D nq hDq t a,
        eval_clrWord_eq, eval_clrWord_eq]
      have hm := hpq t a; rw [map_mul] at hm
      linear_combination (∏ j : Fin (M * r), (t j : S) ^ D j) ^ 2 * hm
    have hprod0 := mvpoly_eq_zero_of_eval_ne_zero (fun x => x.isLeft)
      (shiftWord D np * shiftWord D nq)
      (fun v hv => hzero v fun j => hv (Sum.inl j) rfl)
    rcases mul_eq_zero.mp hprod0 with h0 | h0
    · left; change np = 0; rw [clrWord_eq_zero_iff]; intro t a
      have h1 := congrArg (eval (Sum.elim (fun j => (t j : S)) a)) h0
      rw [map_zero, eval_shiftWord D np hDp t a, eval_clrWord_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (t j).ne_zero)
    · right; change nq = 0; rw [clrWord_eq_zero_iff]; intro t a
      have h1 := congrArg (eval (Sum.elim (fun j => (t j : S)) a)) h0
      rw [map_zero, eval_shiftWord D nq hDq t a, eval_clrWord_eq] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (t j).ne_zero)

/-- Concatenating two `wordGroup` elements gives a `wordGroup` element of length `M₁ + M₂`. -/
lemma wordGroup_mul {S : Type} [Field S] {m r K : ℕ}
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial S))ˣ)
    (M₁ M₂ : ℕ)
    (t₁ : Fin (M₁ * r) → Sˣ) (a₁ : Fin M₁ × Bool × Fin K → S)
    (t₂ : Fin (M₂ * r) → Sˣ) (a₂ : Fin M₂ × Bool × Fin K → S) :
    ∃ (t : Fin ((M₁ + M₂) * r) → Sˣ) (a : Fin (M₁ + M₂) × Bool × Fin K → S),
      wordGroup (RingHom.id S) w U V (M₁ + M₂) t a =
        wordGroup (RingHom.id S) w U V M₁ t₁ a₁ * wordGroup (RingHom.id S) w U V M₂ t₂ a₂ := by
  let t : Fin ((M₁ + M₂) * r) → Sˣ := fun idx =>
    let p := wordFinEquiv r (M₁ + M₂) idx
    if h : p.1.val < M₁ then t₁ ((wordFinEquiv r M₁).symm (⟨p.1.val, h⟩, p.2))
    else t₂ ((wordFinEquiv r M₂).symm (⟨p.1.val - M₁, by omega⟩, p.2))
  let a : Fin (M₁ + M₂) × Bool × Fin K → S := fun ⟨j, bl, k⟩ =>
    if h : j.val < M₁ then a₁ (⟨j.val, h⟩, bl, k)
    else a₂ (⟨j.val - M₁, by omega⟩, bl, k)
  refine ⟨t, a, ?_⟩
  unfold wordGroup
  have hsplit : List.finRange (M₁ + M₂) =
      (List.finRange M₁).map (Fin.castAdd M₂) ++ (List.finRange M₂).map (Fin.natAdd M₁) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_finRange]
      by_cases hi : i < M₁
      · rw [List.getElem_append_left (by simp [hi])]; simp
      · rw [List.getElem_append_right (by simp; omega)]; ext; simp; omega
  rw [hsplit, foldUnitsMul_append]
  have hmap : ∀ {A B : Type} (l : List A) (e : A → B) (f : B → (Matrix (Fin m) (Fin m) S)ˣ),
      foldUnitsMul (l.map e) f = foldUnitsMul l (fun x => f (e x)) := fun l e f => by
    unfold foldUnitsMul; exact List.foldl_map ..
  rw [hmap, hmap]
  congr 1
  · congr 1; funext j
    have hlt : (Fin.castAdd M₂ j).val < M₁ := j.isLt
    have ht : (fun l => t ((wordFinEquiv r (M₁ + M₂)).symm (Fin.castAdd M₂ j, l))) =
        fun l => t₁ ((wordFinEquiv r M₁).symm (j, l)) := funext fun l => by
      simp [t, Equiv.apply_symm_apply, hlt]
    have ha : ∀ bl k, a (Fin.castAdd M₂ j, bl, k) = a₁ (j, bl, k) := fun bl k => by
      simp [a, hlt]
    simp [ht, ha]
  · congr 1; funext j
    have hge : ¬ (Fin.natAdd M₁ j).val < M₁ := by simp
    have ht : (fun l => t ((wordFinEquiv r (M₁ + M₂)).symm (Fin.natAdd M₁ j, l))) =
        fun l => t₂ ((wordFinEquiv r M₂).symm (j, l)) := funext fun l => by
      simp [t, Equiv.apply_symm_apply, hge]
    have ha : ∀ bl k, a (Fin.natAdd M₁ j, bl, k) = a₂ (j, bl, k) := fun bl k => by
      simp [a, hge]
    simp [ht, ha]

/-- `wordGroup` stabilizes to `vanIdeal G` if `U_k, V_k` are additive 1-parameter subgroups in `G`
generating a Zariski-dense subgroup of `G`! -/
theorem word_stabilizes_to_vanIdeal {S : Type} [Field S] [Infinite S] {m r K : ℕ}
    (G : Subgroup (Matrix (Fin m) (Fin m) S)ˣ)
    (w : Fin m → Fin r → ℤ)
    (U V : Fin K → (Matrix (Fin m) (Fin m) (Polynomial S))ˣ)
    (hT_mem : ∀ s : Fin r → Sˣ, torUnit w s ∈ G)
    (hU_mem : ∀ k x, evalPolyUnit (RingHom.id S) (U k) x ∈ G)
    (hV_mem : ∀ k x, evalPolyUnit (RingHom.id S) (V k) x ∈ G)
    (hU_zero : ∀ k, evalPolyUnit (RingHom.id S) (U k) 0 = 1)
    (hV_zero : ∀ k, evalPolyUnit (RingHom.id S) (V k) 0 = 1)
    (hU_neg : ∀ k x, (evalPolyUnit (RingHom.id S) (U k) x)⁻¹ = evalPolyUnit (RingHom.id S) (U k) (-x))
    (hV_neg : ∀ k x, (evalPolyUnit (RingHom.id S) (V k) x)⁻¹ = evalPolyUnit (RingHom.id S) (V k) (-x))
    (hdense : ∀ p : MvPolynomial (Bool × Fin m × Fin m) S,
      (∀ g ∈ Subgroup.closure
        ({g : (Matrix (Fin m) (Fin m) S)ˣ | ∃ s, g = torUnit w s} ∪
         {g | ∃ k x, g = evalPolyUnit (RingHom.id S) (U k) x ∨ g = evalPolyUnit (RingHom.id S) (V k) x}),
        eval (matPt g) p = 0) →
      p ∈ vanIdeal G) :
    ∃ M₀ ≤ Fintype.card (Bool × Fin m × Fin m) + 1,
      ∀ M ≥ M₀, vanWord w U V M = vanIdeal G := by
  classical
  have htor_one : torUnit (R := S) w (fun _ => 1) = 1 := by
    apply Units.ext; ext i j; by_cases h : i = j <;> simp [torUnit, diagUnit, h]
  have hword_mem : ∀ M t a, wordGroup (RingHom.id S) w U V M t a ∈ G := fun M t a => by
    unfold wordGroup
    have hfold : ∀ {α : Type} (l : List α) (f : α → (Matrix (Fin m) (Fin m) S)ˣ),
        (∀ x ∈ l, f x ∈ G) → foldUnitsMul l f ∈ G := fun l f hf => by
      unfold foldUnitsMul
      suffices ∀ acc ∈ G, l.foldl (fun u x => u * f x) acc ∈ G from this 1 G.one_mem
      induction l with
      | nil => intro acc h; exact h
      | cons x l ih =>
        intro acc h
        exact ih (fun y hy => hf y (List.mem_cons_of_mem _ hy)) _ (G.mul_mem h (hf x (List.mem_cons_self ..)))
    refine hfold _ _ fun j _ => G.mul_mem (hT_mem _) (G.mul_mem (hfold _ _ fun k _ => hU_mem k _)
      (hfold _ _ fun k _ => hV_mem k _))
  have hword_one : ∃ t a, wordGroup (RingHom.id S) w U V 1 t a = 1 := by
    refine ⟨fun _ => 1, fun _ => 0, ?_⟩
    unfold wordGroup
    have h1 : foldUnitsMul (List.finRange K) (fun k => evalPolyUnit (RingHom.id S) (U k) 0) = 1 :=
      foldUnitsMul_eq_one _ _ fun k _ => hU_zero k
    have h2 : foldUnitsMul (List.finRange K) (fun k => evalPolyUnit (RingHom.id S) (V k) 0) = 1 :=
      foldUnitsMul_eq_one _ _ fun k _ => hV_zero k
    rw [show List.finRange 1 = [0] by rfl]
    unfold foldUnitsMul at h1 h2
    simp only [foldUnitsMul, List.foldl_cons, List.foldl_nil, one_mul, htor_one]
    rw [h1, h2, mul_one]
  have hanti : ∀ M, vanWord w U V (M + 1) ≤ vanWord w U V M := fun M p hp => by
    change clrWord w U V M p = 0; rw [clrWord_eq_zero_iff]
    intro t₁ a₁
    obtain ⟨t₂, a₂, h2⟩ := hword_one
    obtain ⟨t, a, heq⟩ := wordGroup_mul w U V M 1 t₁ a₁ t₂ a₂
    rw [h2, mul_one] at heq
    rw [← heq]; exact (clrWord_eq_zero_iff w U V (M + 1) p).mp hp t a
  have hvan_le : ∀ M, vanIdeal G ≤ vanWord w U V M := fun M p hp => by
    change clrWord w U V M p = 0; rw [clrWord_eq_zero_iff]
    intro t a; exact hp _ (hword_mem M t a)
  have hanti_le : ∀ M₁ M₂, M₁ ≤ M₂ → vanWord w U V M₂ ≤ vanWord w U V M₁ := by
    intro M₁ M₂ hle; induction hle with
    | refl => exact le_refl _
    | step _ ih => exact le_trans (hanti _) ih
  have hstab : ∀ M, vanWord w U V (M + 1) = vanWord w U V M → vanWord w U V M = vanIdeal G := by
    intro M heq
    refine le_antisymm ?_ (hvan_le M)
    have hstep_all : ∀ k : ℕ, vanWord w U V M ≤ vanWord w U V (M + k) := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        intro p hp
        change clrWord w U V (M + k + 1) p = 0; rw [clrWord_eq_zero_iff]
        intro t a
        -- Peel off last step `h : S_1`, apply `ih` to `p(· * h)`!
        let t₁ : Fin ((M + k) * r) → Sˣ := fun idx =>
          let q := wordFinEquiv r (M + k) idx
          t ((wordFinEquiv r (M + k + 1)).symm (Fin.castAdd 1 q.1, q.2))
        let a₁ : Fin (M + k) × Bool × Fin K → S := fun ⟨j, bl, c⟩ => a (Fin.castAdd 1 j, bl, c)
        let t₂ : Fin (1 * r) → Sˣ := fun idx =>
          let q := wordFinEquiv r 1 idx
          t ((wordFinEquiv r (M + k + 1)).symm (Fin.natAdd (M + k) q.1, q.2))
        let a₂ : Fin 1 × Bool × Fin K → S := fun ⟨j, bl, c⟩ => a (Fin.natAdd (M + k) j, bl, c)
        let g₂ := wordGroup (RingHom.id S) w U V 1 t₂ a₂
        have hg_split : wordGroup (RingHom.id S) w U V (M + k + 1) t a =
            wordGroup (RingHom.id S) w U V (M + k) t₁ a₁ * g₂ := by
          unfold wordGroup
          have hfr : List.finRange (M + k + 1) =
              (List.finRange (M + k)).map (Fin.castAdd 1) ++ [Fin.natAdd (M + k) 0] := by
            apply List.ext_getElem
            · simp
            · intro i h1 h2
              simp only [List.getElem_finRange]
              by_cases hi : i < M + k
              · rw [List.getElem_append_left (by simp [hi])]; simp
              · rw [List.getElem_append_right (by simp; omega)]
                have hi' : i = M + k := by simp at h1; omega
                ext; simp [hi']
          rw [hfr, foldUnitsMul_append]
          congr 1
          · unfold foldUnitsMul; rw [List.foldl_map]
            refine congrArg (fun fn : Fin (M + k) → (Matrix (Fin m) (Fin m) S)ˣ =>
              List.foldl (fun u x => u * fn x) 1 (List.finRange (M + k)))
              (funext fun j => ?_)
            simp only [t₁, a₁, Equiv.apply_symm_apply]
          · unfold g₂ wordGroup
            simp only [foldUnitsMul, show List.finRange 1 = [0] by rfl, List.foldl_cons, List.foldl_nil,
              one_mul, t₂, a₂, Equiv.apply_symm_apply]
        rw [hg_split]
        let p' : MvPolynomial (Bool × Fin m × Fin m) S :=
          eval₂ C (fun z => if z.1 then ∑ u, X (true, z.2.1, u) * C (g₂.val u z.2.2)
                            else ∑ u, C (g₂.inv z.2.1 u) * X (false, u, z.2.2)) p
        have hp'_ev : ∀ x : (Matrix (Fin m) (Fin m) S)ˣ, eval (matPt x) p' = eval (matPt (x * g₂)) p := fun x => by
          dsimp only [p']
          have h := MvPolynomial.hom_eval₂ p C (eval₂Hom (RingHom.id S) (matPt x))
            (fun z => if z.1 then ∑ u, X (true, z.2.1, u) * C (g₂.val u z.2.2)
                      else ∑ u, C (g₂.inv z.2.1 u) * X (false, u, z.2.2))
          rw [show (eval₂Hom (RingHom.id S) (matPt x)).comp C = RingHom.id S from RingHom.ext fun c => by simp] at h
          change eval₂Hom (RingHom.id S) (matPt x) _ = _
          rw [h]; refine congrArg (fun f => eval f p) (funext fun ⟨bl, i, j⟩ => by
            cases bl
            · simp [matPt, Matrix.mul_apply]
            · simp [matPt, Matrix.mul_apply])
        have hp'_in_M : p' ∈ vanWord w U V M := by
          change clrWord w U V M p' = 0; rw [clrWord_eq_zero_iff]
          intro s₁ b₁
          rw [hp'_ev]
          obtain ⟨s, b, hsb⟩ := wordGroup_mul w U V M 1 s₁ b₁ t₂ a₂
          rw [← hsb]
          have hp_M1 : p ∈ vanWord w U V (M + 1) := heq.symm ▸ hp
          exact (clrWord_eq_zero_iff w U V (M + 1) p).mp hp_M1 s b
        exact (hp'_ev _).symm.trans ((clrWord_eq_zero_iff w U V (M + k) p').mp (ih hp'_in_M) t₁ a₁)
    intro p hp
    apply hdense; intro g hg
    have hgen_S1 : ∀ x,
        (x ∈ ({g : (Matrix (Fin m) (Fin m) S)ˣ | ∃ s, g = torUnit w s} ∪
              {g | ∃ k y, g = evalPolyUnit (RingHom.id S) (U k) y ∨ g = evalPolyUnit (RingHom.id S) (V k) y})) →
        ∃ t a, wordGroup (RingHom.id S) w U V 1 t a = x := by
      rintro x (⟨s, rfl⟩ | ⟨k, y, rfl | rfl⟩)
      · refine ⟨fun idx => s (wordFinEquiv r 1 idx).2, fun _ => 0, ?_⟩
        unfold wordGroup
        have hu1 := foldUnitsMul_eq_one (List.finRange K) (fun k => evalPolyUnit (RingHom.id S) (U k) 0)
          (fun c _ => hU_zero c)
        have hv1 := foldUnitsMul_eq_one (List.finRange K) (fun k => evalPolyUnit (RingHom.id S) (V k) 0)
          (fun c _ => hV_zero c)
        simp only [foldUnitsMul, show List.finRange 1 = [0] by rfl, List.foldl_cons, List.foldl_nil, one_mul]
        unfold foldUnitsMul at hu1 hv1
        rw [hu1, hv1, mul_one, mul_one]
        congr 1; funext l; simp [Equiv.apply_symm_apply]
      · refine ⟨fun _ => 1, fun ⟨_, bl, c⟩ => if bl = false ∧ c = k then y else 0, ?_⟩
        unfold wordGroup; rw [show List.finRange 1 = [0] by rfl]
        simp only [foldUnitsMul, List.foldl_cons, List.foldl_nil, one_mul, htor_one]
        have hu : foldUnitsMul (List.finRange K)
            (fun c => evalPolyUnit (RingHom.id S) (U c) (if (false = false ∧ c = k) then y else 0)) =
            evalPolyUnit (RingHom.id S) (U k) y := by
          have := foldUnitsMul_single (List.finRange K) (List.nodup_finRange K)
            (fun c => evalPolyUnit (RingHom.id S) (U c) (if (false = false ∧ c = k) then y else 0))
            k (List.mem_finRange k) (fun c _ hne => by simp [hne, hU_zero])
          simpa using this
        have hv : foldUnitsMul (List.finRange K)
            (fun c => evalPolyUnit (RingHom.id S) (V c) (if (true = false ∧ c = k) then y else 0)) = 1 :=
          foldUnitsMul_eq_one _ _ fun c _ => by simp [hV_zero]
        unfold foldUnitsMul at hu hv
        simp only [eq_self, true_and] at hu hv
        simp only [true_and]; rw [hu, hv, mul_one]
      · refine ⟨fun _ => 1, fun ⟨_, bl, c⟩ => if bl = true ∧ c = k then y else 0, ?_⟩
        unfold wordGroup; rw [show List.finRange 1 = [0] by rfl]
        simp only [foldUnitsMul, List.foldl_cons, List.foldl_nil, one_mul, htor_one]
        have hu : foldUnitsMul (List.finRange K)
            (fun c => evalPolyUnit (RingHom.id S) (U c) (if (false = true ∧ c = k) then y else 0)) = 1 :=
          foldUnitsMul_eq_one _ _ fun c _ => by simp [hU_zero]
        have hv : foldUnitsMul (List.finRange K)
            (fun c => evalPolyUnit (RingHom.id S) (V c) (if (true = true ∧ c = k) then y else 0)) =
            evalPolyUnit (RingHom.id S) (V k) y := by
          have := foldUnitsMul_single (List.finRange K) (List.nodup_finRange K)
            (fun c => evalPolyUnit (RingHom.id S) (V c) (if (true = true ∧ c = k) then y else 0))
            k (List.mem_finRange k) (fun c _ hne => by simp [hne, hV_zero])
          simpa using this
        unfold foldUnitsMul at hu hv
        simp only [eq_self, true_and] at hu hv
        simp only [true_and]; rw [hu, hv, one_mul]
    have hinv_S1 : ∀ x,
        (x ∈ ({g : (Matrix (Fin m) (Fin m) S)ˣ | ∃ s, g = torUnit w s} ∪
              {g | ∃ k y, g = evalPolyUnit (RingHom.id S) (U k) y ∨ g = evalPolyUnit (RingHom.id S) (V k) y})) →
        ∃ t a, wordGroup (RingHom.id S) w U V 1 t a = x⁻¹ := by
      rintro x (⟨s, rfl⟩ | ⟨k, y, rfl | rfl⟩)
      · apply hgen_S1; left; refine ⟨fun l => (s l)⁻¹, ?_⟩
        have hm : torUnit w (fun l => (s l)⁻¹) * torUnit w s = 1 := by
          apply Units.ext; ext i j
          rw [show (torUnit w (fun l => (s l)⁻¹) * torUnit w s).val =
            (torUnit w (fun l => (s l)⁻¹)).val * (torUnit w s).val from rfl]
          dsimp only [torUnit, diagUnit]
          rw [Matrix.diagonal_mul_diagonal]
          by_cases h : i = j
          · subst h; rw [Matrix.diagonal_apply_eq, Units.val_one, Matrix.one_apply_eq]
            change Units.coeHom S ((∏ l, (s l)⁻¹ ^ w i l) * (∏ l, s l ^ w i l)) = 1
            rw [← Finset.prod_mul_distrib]; simp [inv_zpow]
          · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
        exact (eq_inv_of_mul_eq_one_left hm).symm
      · rw [hU_neg]; exact hgen_S1 _ (Or.inr ⟨k, -y, Or.inl rfl⟩)
      · rw [hV_neg]; exact hgen_S1 _ (Or.inr ⟨k, -y, Or.inr rfl⟩)
    have hex_k : ∃ k t a, wordGroup (RingHom.id S) w U V k t a = g := by
      let S_gen : Set (Matrix (Fin m) (Fin m) S)ˣ :=
        {g | ∃ s, g = torUnit w s} ∪
        {g | ∃ k y, g = evalPolyUnit (RingHom.id S) (U k) y ∨ g = evalPolyUnit (RingHom.id S) (V k) y}
      have hboth : ∀ z ∈ Subgroup.closure S_gen,
          (∃ k t a, wordGroup (RingHom.id S) w U V k t a = z) ∧
          (∃ k t a, wordGroup (RingHom.id S) w U V k t a = z⁻¹) := fun z hz => by
        refine Subgroup.closure_induction ?_
          ⟨⟨0, fun _ => 1, fun _ => 0, by simp [wordGroup, foldUnitsMul]⟩,
           ⟨0, fun _ => 1, fun _ => 0, by simp [wordGroup, foldUnitsMul]⟩⟩
          ?_ ?_ hz
        · intro x hx; exact ⟨let ⟨t, a, h⟩ := hgen_S1 x hx; ⟨1, t, a, h⟩,
                             let ⟨t, a, h⟩ := hinv_S1 x hx; ⟨1, t, a, h⟩⟩
        · rintro x y _ _ ⟨⟨k₁, t₁, a₁, h1⟩, ⟨k₁', t₁', a₁', h1'⟩⟩
                          ⟨⟨k₂, t₂, a₂, h2⟩, ⟨k₂', t₂', a₂', h2'⟩⟩
          constructor
          · obtain ⟨t, a, h⟩ := wordGroup_mul w U V k₁ k₂ t₁ a₁ t₂ a₂
            exact ⟨k₁ + k₂, t, a, h.trans (by rw [h1, h2])⟩
          · rw [mul_inv_rev]
            obtain ⟨t, a, h⟩ := wordGroup_mul w U V k₂' k₁' t₂' a₂' t₁' a₁'
            exact ⟨k₂' + k₁', t, a, h.trans (by rw [h2', h1'])⟩
        · rintro x _ ⟨h1, h2⟩; exact ⟨h2, by rwa [inv_inv]⟩
      exact (hboth g hg).1
    obtain ⟨k, t, a, rfl⟩ := hex_k
    have hmem_k : p ∈ vanWord w U V k :=
      hanti_le k (M + k) (Nat.le_add_left k M) (hstep_all k hp)
    exact (clrWord_eq_zero_iff w U V k p).mp hmem_k t a
  obtain ⟨M₀, hM₀_le, hM₀_eq⟩ :=
    ideal_eq_of_stabilizing_primes (vanWord w U V) (vanIdeal G) (vanWord_isPrime w U V) hanti hstab
  exact ⟨M₀, hM₀_le, fun M hM => le_antisymm (hM₀_eq ▸ hanti_le M₀ M hM) (hvan_le M)⟩

end
end V4UMPA
