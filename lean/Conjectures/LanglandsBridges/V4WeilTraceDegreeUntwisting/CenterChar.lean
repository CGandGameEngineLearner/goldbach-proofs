import Mathlib
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Coroots
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Bruhat
import Conjectures.LanglandsBridges.ReductiveWeylPrimeFourConditions.Flags
import Conjectures.LanglandsBridges.V4InnerChartChangeOverCompletions

/-!
Characteristic-free center characterization for `V4WeilTraceDegreeUntwisting`.

Exports (in `namespace V4WTDU`):
1. `central_torus_of_eval_roots_eq_one`:
   Over ANY algebraically closed field `R`, if `md R H m D'` holds and `c : Fin r → Rˣ`
   satisfies `∀ d ∈ D', ev c d.1 = 1`, then `∀ x ∈ H, T m c * x.val = x.val * T m c`.
2. `central_of_orth_roots_entries`:
   If `md B G w D` holds over an algebraically closed field `B` and `e : Fin r → ℤ`
   satisfies `∀ d ∈ D, pair d.1 e = 0`, then every `x ∈ G` vanishes on entries `(i, j)`
   with `pair (w i) e ≠ pair (w j) e`.
3. `entries_zero_of_eqs` and `central_torus_commute_of_eqs`:
   Lifting entry vanishing and torus commutation from `G ≤ GL_n(B)` defined by integral
   polynomial equations `S` to any field extension `inc : B →+* E`.
-/

namespace V4WTDU
noncomputable section

open scoped Classical

abbrev X (r : ℕ) := Fin r → ℤ
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R
abbrev Z (n : ℕ) := Bool × Fin n × Fin n

def pair {r : ℕ} (a b : X r) : ℤ := ∑ i, a i * b i

def ev {R : Type} [Field R] {r : ℕ} (t : Fin r → Rˣ) (x : X r) : Rˣ :=
  ∏ i, t i ^ x i

def T {R : Type} [Field R] {n r : ℕ} (m : Fin n → X r) (t : Fin r → Rˣ) : Mat n R :=
  Matrix.diagonal fun i => (ev t (m i)).val

def cd {R : Type} {n : ℕ} (a b : Mat n R) (i : Z n) : R :=
  if i.1 then a i.2.1 i.2.2 else b i.2.1 i.2.2

def pin {R : Type} [Field R] {n r : ℕ}
    (H : Subgroup (Mat n R)ˣ) (m : Fin n → X r) (a : X r) (t : Mat n R) : Prop :=
  t ≠ 0 ∧
  (∀ i j, t i j ≠ 0 → m i - m j = a) ∧
  ∀ f : MvPolynomial (Z n) R, (∀ x ∈ H, MvPolynomial.eval (cd x.val x.inv) f = 0) →
    (MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
      (fun i => Polynomial.C (cd (1 : Mat n R) 1 i) +
        (Polynomial.X : Polynomial R) * Polynomial.C (cd t (-t) i)) f).coeff 1 = 0

def md (R : Type) [Field R] {n r : ℕ}
    (H : Subgroup (Mat n R)ˣ) (m : Fin n → X r) (D' : Finset (X r × X r)) : Prop :=
  let vn := fun f : MvPolynomial (Z n) R =>
    ∀ g ∈ H, MvPolynomial.eval (cd g.val g.inv) f = 0
  let rt := fun a : X r => a ≠ 0 ∧ ∃ A, pin H m a A
  (∀ f h, vn (f * h) → vn f ∨ vn h) ∧
  (∀ g : (Mat n R)ˣ, (∀ f, vn f → MvPolynomial.eval (cd g.val g.inv) f = 0) → g ∈ H) ∧
  (∀ N : Subgroup H, N.Normal → (∀ g ∈ N, (g.val.val - 1) ^ n = 0) → N = ⊥) ∧
  (∀ a : X r, ∃ e : Fin n → ℤ, ∀ j, a j = ∑ i, e i * m i j) ∧
  (∀ t : Fin r → Rˣ, ∃ g ∈ H, g.val = T m t) ∧
  (∀ g ∈ H, (∀ t : Fin r → Rˣ, Commute g.val (T m t)) → ∃ t, g.val = T m t) ∧
  (∀ a b : X r, (a, b) ∈ D' ↔ rt a ∧ pair a b = 2 ∧
    ∃ g ∈ H, ∀ t : Fin r → Rˣ, g.val * T m t * g.inv =
      T m (fun i => t i / ev t a ^ b i))

namespace CenterChar

open LiuWeyl

section AlgebraHelpers
variable {R : Type} [Field R] {n r : ℕ}

private def van (H : Subgroup (Mat n R)ˣ) (f : MvPolynomial (Z n) R) : Prop :=
  ∀ g ∈ H, MvPolynomial.eval (cd g.val g.inv) f = 0

private def pts (H : Subgroup (Mat n R)ˣ) : Set (Mat n R) :=
  {x | ∃ g ∈ H, g.val = x}

private lemma un_inv (x : (Mat n R)ˣ) : x.val⁻¹ = x.inv :=
  Matrix.inv_eq_right_inv x.val_inv

private lemma gd (H : Subgroup (Mat n R)ˣ) : WY.GroupData (pts H) := by
  refine ⟨⟨1, H.one_mem, rfl⟩, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g.isUnit, ⟨g⁻¹, H.inv_mem hg, (un_inv _).symm⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, H.mul_mem hg hx, rfl⟩

private def up : WG.P R n →ₐ[R] MvPolynomial (Z n) R :=
  MvPolynomial.rename (fun i => (true, i))

private lemma van_up {H : Subgroup (Mat n R)ˣ} (f : WG.P R n) :
    van H (up f) ↔ WG.zero (pts H) f := by
  have h (x : (Mat n R)ˣ) : MvPolynomial.eval (cd x.val x.inv) (up f) =
      MvPolynomial.eval (WG.coords x.val) f := MvPolynomial.eval_rename _ _ _
  constructor
  · rintro he _ ⟨x, hx, rfl⟩
    exact (h x).symm.trans (he x hx)
  · intro he x hx
    exact (h x).trans (he _ ⟨x, hx, rfl⟩)

private lemma md_irr {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') : WG.irred (pts H) := by
  intro f g hv
  have hh := (van_up (H := H) _).mpr hv
  rw [map_mul] at hh
  exact (h.1 _ _ hh).imp (van_up (H := H) _).mp (van_up (H := H) _).mp

private def pairEv {A : Type} [CommRing A] [Algebra R A] (x y : Mat n A) :
    MvPolynomial (Z n) R →ₐ[R] A :=
  MvPolynomial.aeval (cd x y)

private lemma clearPair (f : MvPolynomial (Z n) R) :
    ∃ (d : ℕ) (q : WG.P R n), ∀ (A : Type) [CommRing A] [Algebra R A] (x : Mat n A),
      IsUnit x.det → WG.ev x q = x.det ^ d * pairEv x x⁻¹ f := by
  let Y := WG.genericMatrix R n
  have hdet {A : Type} [CommRing A] [Algebra R A] (x : Mat n A) :
      WG.ev x Y.det = x.det := by
    rw [AlgHom.map_det, WG.generic_eval]
  induction f using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0, MvPolynomial.C c, ?_⟩
    intro A _ _ x _
    simp only [WG.ev, pairEv, MvPolynomial.aeval_C, pow_zero, one_mul]
  | add f g hf hg =>
    obtain ⟨d, q, hq⟩ := hf
    obtain ⟨d', q', hq'⟩ := hg
    refine ⟨d + d', Y.det ^ d' * q + Y.det ^ d * q', ?_⟩
    intro A _ _ x hx
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hdet, hq _ x hx, hq' _ x hx, pow_add, map_add]
    ring
  | mul_X f i hf =>
    obtain ⟨d, q, hq⟩ := hf
    by_cases hi : i.1 = true
    · refine ⟨d, q * MvPolynomial.X i.2, ?_⟩
      intro A _ _ x hx
      rw [map_mul, hq _ x hx, map_mul, mul_assoc]
      simp [WG.ev, pairEv, cd, hi, WG.coords]
    refine ⟨d + 1, q * Y.adjugate i.2.1 i.2.2, ?_⟩
    intro A _ _ x hx
    have hadj : x.adjugate = x.det • x⁻¹ := by
      rw [x.nonsing_inv_apply hx, smul_smul, mul_comm, hx.val_inv_mul, one_smul]
    have hij : WG.ev x (Y.adjugate i.2.1 i.2.2) = x.det * (x⁻¹ i.2.1 i.2.2) := by
      change (WG.ev x).mapMatrix Y.adjugate i.2.1 i.2.2 = _
      rw [AlgHom.map_adjugate, WG.generic_eval, hadj, Matrix.smul_apply, smul_eq_mul]
    have hx' : pairEv (R := R) x x⁻¹ (MvPolynomial.X i) = x⁻¹ i.2.1 i.2.2 := by
      simp [pairEv, cd, hi]
    rw [map_mul, hq _ x hx, hij, map_mul, hx', pow_succ]
    ring

private lemma vanPair {H : Subgroup (Mat n R)ˣ} {A : Type} [CommRing A] [Algebra R A]
    {x : Mat n A} (h : WG.point (pts H) x) (hu : IsUnit x)
    (f : MvPolynomial (Z n) R) (hf : van H f) : pairEv x x⁻¹ f = 0 := by
  obtain ⟨d, q, hq⟩ := clearPair f
  have hz : WG.zero (pts H) q := by
    rintro _ ⟨g, hg, rfl⟩
    rw [← WG.ev_self, hq _ _ ((gd H).det ⟨g, hg, rfl⟩), un_inv, pairEv,
      MvPolynomial.aeval_eq_eval, hf g hg, mul_zero]
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have he := h q hz
  rw [hq _ _ hd] at he
  exact (hd.pow d).mul_right_eq_zero.mp he

private lemma md_closed {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') : WG.closed (pts H) := by
  intro x hx hp
  refine ⟨hx.unit, h.2.1 _ ?_, rfl⟩
  intro f hf
  have he := vanPair hp hx f hf
  rw [pairEv, MvPolynomial.aeval_eq_eval, ← hx.unit_spec, un_inv] at he
  exact he

private lemma pin_lie {H : Subgroup (Mat n R)ˣ} {t : Mat n R} (ht : WG.lie (pts H) t)
    (f : MvPolynomial (Z n) R) (hf : van H f) :
    (MvPolynomial.eval₂ (Polynomial.C : R →+* Polynomial R)
      (fun i => Polynomial.C (cd (1 : Mat n R) 1 i) +
        Polynomial.X * Polynomial.C (cd t (-t) i)) f).coeff 1 = 0 := by
  have h := vanPair ((WG.lie_jet (gd H).one _).mp ht) (WG.firstJet_unit _) f hf
  rw [WG.firstJet_inverse] at h
  have e : (WG.jet R 2).comp (pairEv (R := R) (WG.line t) (WG.line (-t))) =
      pairEv (WG.firstJet t) (WG.firstJet (-t)) := by
    ext i
    simp only [AlgHom.comp_apply, pairEv, MvPolynomial.aeval_X, cd, WG.firstJet, Matrix.map_apply]
    split <;> rfl
  rw [← e, AlgHom.comp_apply, WG.jet_zero, Polynomial.X_pow_dvd_iff] at h
  have hd : (fun i => Polynomial.C (cd (1 : Mat n R) 1 i) +
      Polynomial.X * Polynomial.C (cd t (-t) i)) = cd (WG.line t) (WG.line (-t)) := by
    funext i
    simp only [cd, WG.line, Matrix.of_apply]
    split <;> rw [mul_comm Polynomial.X]
  rw [hd]
  exact h 1 (by decide)

private lemma torus {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') (x : Mat n R) (hx : WY.T (pts H) x) :
    ∃ t, x = T m t := by
  obtain ⟨⟨g, hg, rfl⟩, hd⟩ := hx
  apply h.2.2.2.2.2.1 g hg
  intro t
  rw [WY.diag_eq hd, T]
  change _ * _ = _ * _
  simp only [Matrix.diagonal_mul_diagonal, mul_comm]

private lemma maxt {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') : WG.maxT (pts H) := by
  rintro _ ⟨g, hg, rfl⟩ hf
  obtain ⟨t, e⟩ := h.2.2.2.2.2.1 g hg (fun a => hf _ ⟨h.2.2.2.2.1 a,
    fun i j l => Matrix.diagonal_apply_ne _ l⟩)
  exact ⟨⟨g, hg, rfl⟩, by rw [e]; exact fun i j l => Matrix.diagonal_apply_ne _ l⟩

private lemma is_co {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') (s : Fin r) :
    WY.co (pts H) (fun i => m i s) := by
  intro c
  let u (j : Fin r) := if j = s then c else 1
  have he : T m u = WY.pt (fun i => m i s) c := by
    simp [T, ev, u, WY.pt, ite_pow]
  rw [← he]
  exact h.2.2.2.2.1 u

private lemma torparam {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') : WG.torusParam (pts H) := by
  intro x hx
  obtain ⟨t, rfl⟩ := torus h x hx
  refine ⟨r, t, fun j i => m i j, is_co h, fun i => ?_⟩
  rw [T, Matrix.diagonal_apply_eq]
  exact map_prod (Units.coeHom R) (fun j => t j ^ m i j) Finset.univ

private lemma red {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}
    (h : md R H m D') : WC.Reductive (pts H) := by
  intro N hN
  let M : Subgroup H :=
    { carrier := {x | x.val.val ∈ N}
      one_mem' := N.one_mem
      mul_mem' := fun {a b} ha hb => N.mul_mem ha hb
      inv_mem' := fun {a} ha => by
        change a.val.inv ∈ N
        rw [← un_inv]
        exact (hN _ ha).2.1 }
  have hn : M.Normal := by
    constructor
    intro x hx y
    change y.val.val * x.val.val * y.val.inv ∈ N
    rw [← un_inv]
    exact (hN _ hx).2.2.2 _ ⟨y.val, y.property, rfl⟩
  have he := h.2.2.1 M hn (fun x hx => (hN _ hx).2.2.1)
  intro x hx
  obtain ⟨g, hg, rfl⟩ := (hN _ hx).1
  have hmem : (⟨g, hg⟩ : H) ∈ M := hx
  rw [he, Subgroup.mem_bot] at hmem
  exact congrArg (fun y : H => y.val.val) hmem

private def each (m : Fin n → X r) (e : Fin n → ℤ) : X r := ∑ i, e i • m i

private lemma each_apply (m : Fin n → X r) (e : Fin n → ℤ) (j : Fin r) :
    each m e j = ∑ i, e i * m i j := by
  simp [each, Finset.sum_apply]

private lemma powers {C : Type} [CommGroup C] {ι : Type} (t : C) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, t ^ f i = t ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih => rw [Finset.sum_insert his, Finset.prod_insert his, zpow_add, ih]

private lemma ev_add (t : Fin r → Rˣ) (x y : X r) : ev t (x + y) = ev t x * ev t y := by
  simp [ev, zpow_add, Finset.prod_mul_distrib]

private lemma ev_sub (t : Fin r → Rˣ) (x y : X r) : ev t (x - y) = ev t x / ev t y := by
  simp only [ev, Pi.sub_apply, zpow_sub, div_eq_mul_inv, Finset.prod_mul_distrib,
    Finset.prod_inv_distrib]

private lemma ev_single (t : Fin r → Rˣ) (j : Fin r) : ev t (Pi.single j 1) = t j := by
  simp [ev, Pi.single_apply]

private lemma ev_smul (t : Fin r → Rˣ) (d : ℤ) (x : X r) : ev t (d • x) = ev t x ^ d := by
  rw [ev, ev, ← Finset.prod_zpow]
  apply Finset.prod_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, zpow_mul]

private lemma ev_each (t : Fin r → Rˣ) (m : Fin n → X r) (e : Fin n → ℤ) :
    ev t (each m e) = ∏ i, ev t (m i) ^ e i := by
  unfold each
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp [ev]
  | @insert i s his ih => rw [Finset.sum_insert his, ev_add, ev_smul, ih, Finset.prod_insert his]

private lemma div_weight (t : Fin r → Rˣ) (a b u : X r) :
    ev (fun i => t i / ev t a ^ b i) u = ev t u / ev t a ^ pair u b := by
  simp only [ev, div_zpow, Finset.prod_div_distrib, ← zpow_mul, powers, pair]
  simp only [mul_comm]

private lemma ev_pow_eq (s : Rˣ) (e x : X r) :
    ev (fun j => s ^ e j) x = s ^ pair x e := by
  simp only [ev, ← zpow_mul, powers, pair]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private lemma recover [Infinite R] {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r}
    {D' : Finset (X r × X r)} (hm : md R H m D') {z : Fin n → ℤ} (hc : WY.co (pts H) z) :
    ∃ b : X r, ∀ i, pair (m i) b = z i := by
  have hspan (a : X r) : ∃ e, a = each m e := by
    obtain ⟨e, he⟩ := hm.2.2.2.1 a
    exact ⟨e, funext fun j => (he j).trans (each_apply _ _ _).symm⟩
  choose e he using fun j => hspan (Pi.single j 1)
  let b : X r := fun j => ∑ i, z i * e j i
  refine ⟨b, fun i => WY.zpow_eq_ext (k := R) fun c => ?_⟩
  obtain ⟨t, ht⟩ := torus hm _ ⟨hc c, WY.pt_diag _ _⟩
  have h1 (j) : ev t (m j) = c ^ z j := by
    apply Units.ext
    simpa only [T, WY.pt, Matrix.diagonal_apply_eq] using
      congrArg (fun y : Mat n R => y j j) ht.symm
  have h2 (j) : t j = c ^ b j := by
    rw [← ev_single t j, he, ev_each]
    simp only [h1, b, powers, ← zpow_mul]
  apply congrArg Units.val
  rw [← h1]
  simp only [ev, h2, ← zpow_mul, pair, powers]
  simp only [mul_comm]

end AlgebraHelpers

section CenterProof
variable {R : Type} [Field R] [IsAlgClosed R] {n r : ℕ}
variable {H : Subgroup (Mat n R)ˣ} {m : Fin n → X r} {D' : Finset (X r × X r)}

private lemma coroot {x : Mat n R} {i j : Fin n} (RL : WY.RankLine (pts H) x i j) :
    ∃ v : Fin n → ℤ, WY.co (pts H) v ∧ v i - v j = 2 ∧
      ∀ a b, RL.z a b ≠ 0 → ∀ u, WY.co (pts H) u → u b - u a = (u i - u j) * v b := by
  obtain ⟨b, q, hu, hh, he⟩ := RL.factor
  choose v hv _ using RL.coroot_coord hu hh he
  have hc : WY.co (pts H) v := by
    apply WG.co_sat RL.group RL.d_pos.ne'
    have eq : WG.wt i j RL.w • v = RL.w + -RL.wr := by
      ext s
      rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, ← hv]
    rw [eq]
    exact RL.group.co_add RL.cw (RL.group.co_neg RL.cwr)
  refine ⟨v, hc, ?_, ?_⟩
  · apply mul_left_cancel₀ RL.d_pos.ne'
    rw [mul_sub, ← hv, ← hv]
    have h := RL.wr_diff
    rw [WG.wt]
    omega
  · intro a b hn u hu
    let d := WG.wt i j RL.w
    let c := u i - u j
    let s := d • u + -(c • RL.w)
    have hs : WY.co (pts H) s := RL.group.co_add (RL.group.co_zsmul _ hu)
      (RL.group.co_neg (RL.group.co_zsmul _ RL.cw))
    have h0 : s i = s j := by
      simp only [s, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, d, c, WG.wt]
      ring
    have h1 : s a = s b := by
      by_contra h'
      exact hn (RL.z_fix s ⟨hs, h0⟩ a b h')
    simp only [s, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at h1
    have hz : RL.w a = RL.wr b := RL.link hn ⟨RL.w, RL.cw⟩
    rw [hz] at h1
    apply mul_left_cancel₀ RL.d_pos.ne'
    change d * (u b - u a) = d * (c * v b)
    linear_combination -h1 + c * hv b

private lemma rankline_mem_D' (h : md R H m D')
    {x : Mat n R} {i j : Fin n} (RL : WY.RankLine (pts H) x i j) :
    ∃ b : X r, (m i - m j, b) ∈ D' := by
  obtain ⟨v, hv, hd, ha⟩ := coroot RL
  obtain ⟨b, hb⟩ := recover h hv
  let a := m i - m j
  have he : pair a b = 2 := by
    unfold a pair
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    rw [← hd, ← hb, ← hb]; rfl
  have hn' : a ≠ 0 := by
    intro e
    simp [e, pair] at he
  have hpin : pin H m a x := by
    refine ⟨fun e => RL.nz (by rw [e]; rfl), ?_, pin_lie RL.lx⟩
    intro p q hq
    funext l
    exact RL.pureX p q hq _ (is_co h l)
  refine ⟨b, (h.2.2.2.2.2.2 a b).mpr ⟨⟨hn', _, hpin⟩, he, ?_⟩⟩
  obtain ⟨g, hg, eg⟩ := RL.norm.1
  refine ⟨g⁻¹, H.inv_mem hg, fun t => ?_⟩
  change g.inv * T m t * g.val = _
  let s := fun l => t l / ev t a ^ b l
  have eq : T m t * g.val = g.val * T m s := by
    ext l o
    rw [T, T, Matrix.diagonal_mul, Matrix.mul_diagonal, eg]
    by_cases hz : RL.z l o = 0
    · rw [hz, zero_mul, mul_zero]
    have hw : m o - m l = v o • a := by
      funext k
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
      exact ha l o hz _ (is_co h k)
    have hw' : ev s (m o) = ev t (m l) := by
      rw [show ev s (m o) = _ from div_weight t a b _, hb, ← ev_smul, ← hw, ev_sub, div_div_cancel]
    rw [hw', mul_comm]
  rw [mul_assoc, eq, ← mul_assoc, g.inv_val, one_mul]

private def diagProd (m : Fin n → X r) (c : Fin r → Rˣ) (s : Finset (Fin r)) : Mat n R :=
  Matrix.diagonal fun k => (∏ l ∈ s, c l ^ m k l : Rˣ).val

omit [IsAlgClosed R] in
private lemma diagProd_univ (m : Fin n → X r) (c : Fin r → Rˣ) :
    diagProd m c Finset.univ = T m c := rfl

omit [IsAlgClosed R] in
private lemma diagProd_empty (m : Fin n → X r) (c : Fin r → Rˣ) :
    diagProd m c ∅ = 1 := by
  ext a b
  simp [diagProd, Matrix.diagonal_apply, Matrix.one_apply]

omit [IsAlgClosed R] in
private lemma diagProd_insert (m : Fin n → X r) (c : Fin r → Rˣ) {l : Fin r}
    {s : Finset (Fin r)} (hl : l ∉ s) :
    diagProd m c (insert l s) = WY.pt (fun k => m k l) (c l) * diagProd m c s := by
  ext a b
  simp only [diagProd, WY.pt, Matrix.diagonal_mul_diagonal]
  by_cases hab : a = b
  · subst hab
    simp [Finset.prod_insert hl]
  · simp [hab]

omit [IsAlgClosed R] in
private lemma diagProd_isUnit_det (m : Fin n → X r) (c : Fin r → Rˣ) (s : Finset (Fin r)) :
    IsUnit (diagProd m c s).det := by
  rw [diagProd, Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro k _
  exact Units.ne_zero _

private lemma rankline_u_comm (h : md R H m D') {c : Fin r → Rˣ} (hc : ∀ d ∈ D', ev c d.1 = 1)
    {x : Mat n R} {i j : Fin n} (RL : WY.RankLine (pts H) x i j) (a : R) :
    Commute (RL.u a) (T m c) := by
  have hev : ev c (m i - m j) = 1 := by
    obtain ⟨b, hb⟩ := rankline_mem_D' h RL
    exact hc _ hb
  have hstep : ∀ s : Finset (Fin r),
      diagProd m c s * RL.u a * (diagProd m c s)⁻¹ =
      RL.u ((∏ l ∈ s, c l ^ (m i l - m j l) : Rˣ).val * a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [diagProd_empty, inv_one, Matrix.one_mul, Matrix.mul_one]
      simp
    | @insert l s hl ih =>
      have hinv : (diagProd m c (insert l s))⁻¹ =
          (diagProd m c s)⁻¹ * (WY.pt (fun k => m k l) (c l))⁻¹ := by
        rw [diagProd_insert m c hl, Matrix.mul_inv_rev]
      rw [hinv, diagProd_insert m c hl]
      calc WY.pt (fun k => m k l) (c l) * diagProd m c s * RL.u a *
            ((diagProd m c s)⁻¹ * (WY.pt (fun k => m k l) (c l))⁻¹)
        _ = WY.pt (fun k => m k l) (c l) * (diagProd m c s * RL.u a * (diagProd m c s)⁻¹) *
              (WY.pt (fun k => m k l) (c l))⁻¹ := by simp only [Matrix.mul_assoc]
        _ = WY.pt (fun k => m k l) (c l) *
              RL.u ((∏ o ∈ s, c o ^ (m i o - m j o) : Rˣ).val * a) *
              (WY.pt (fun k => m k l) (c l))⁻¹ := by rw [ih]
        _ = RL.u (((c l ^ WG.wt i j (fun k => m k l) : Rˣ) : R) *
              ((∏ o ∈ s, c o ^ (m i o - m j o) : Rˣ).val * a)) :=
            RL.u_scale (is_co h l) (c l) _
        _ = RL.u ((∏ o ∈ insert l s, c o ^ (m i o - m j o) : Rˣ).val * a) := by
            congr 1
            rw [Finset.prod_insert hl, Units.val_mul, mul_assoc]
            rfl
  have hfull := hstep Finset.univ
  rw [diagProd_univ] at hfull
  have hprod : (∏ l : Fin r, c l ^ (m i l - m j l) : Rˣ) = 1 := by
    simpa only [ev, Pi.sub_apply] using hev
  rw [hprod, Units.val_one, one_mul] at hfull
  have hdet := diagProd_isUnit_det m c Finset.univ
  rw [diagProd_univ] at hdet
  have hmul := congrArg (fun M => M * T m c) hfull
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ hdet] at hmul
  exact hmul.symm

private lemma rankline_opp_comm (h : md R H m D') {c : Fin r → Rˣ} (hc : ∀ d ∈ D', ev c d.1 = 1)
    {x : Mat n R} {i j : Fin n} (RL : WY.RankLine (pts H) x i j) (a : R) :
    Commute (RL.opp a) (T m c) := by
  have hev : ev c (m i - m j) = 1 := by
    obtain ⟨b, hb⟩ := rankline_mem_D' h RL
    exact hc _ hb
  have hstep : ∀ s : Finset (Fin r),
      diagProd m c s * RL.opp a * (diagProd m c s)⁻¹ =
      RL.opp ((∏ l ∈ s, c l ^ (-(m i l - m j l)) : Rˣ).val * a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      rw [diagProd_empty, inv_one, Matrix.one_mul, Matrix.mul_one]
      simp
    | @insert l s hl ih =>
      have hinv : (diagProd m c (insert l s))⁻¹ =
          (diagProd m c s)⁻¹ * (WY.pt (fun k => m k l) (c l))⁻¹ := by
        rw [diagProd_insert m c hl, Matrix.mul_inv_rev]
      rw [hinv, diagProd_insert m c hl]
      calc WY.pt (fun k => m k l) (c l) * diagProd m c s * RL.opp a *
            ((diagProd m c s)⁻¹ * (WY.pt (fun k => m k l) (c l))⁻¹)
        _ = WY.pt (fun k => m k l) (c l) * (diagProd m c s * RL.opp a * (diagProd m c s)⁻¹) *
              (WY.pt (fun k => m k l) (c l))⁻¹ := by simp only [Matrix.mul_assoc]
        _ = WY.pt (fun k => m k l) (c l) *
              RL.opp ((∏ o ∈ s, c o ^ (-(m i o - m j o)) : Rˣ).val * a) *
              (WY.pt (fun k => m k l) (c l))⁻¹ := by rw [ih]
        _ = RL.opp (((c l ^ (-WG.wt i j (fun k => m k l)) : Rˣ) : R) *
              ((∏ o ∈ s, c o ^ (-(m i o - m j o)) : Rˣ).val * a)) :=
            RL.opp_scale ⟨fun k => m k l, is_co h l⟩ (c l) _
        _ = RL.opp ((∏ o ∈ insert l s, c o ^ (-(m i o - m j o)) : Rˣ).val * a) := by
            congr 1
            rw [Finset.prod_insert hl, Units.val_mul, mul_assoc]
            rfl
  have hfull := hstep Finset.univ
  rw [diagProd_univ] at hfull
  have hprod : (∏ l : Fin r, c l ^ (-(m i l - m j l)) : Rˣ) = 1 := by
    have h1 : (∏ l : Fin r, c l ^ (-(m i l - m j l)) : Rˣ) = (ev c (m i - m j))⁻¹ := by
      simp only [ev, Pi.sub_apply, zpow_neg, Finset.prod_inv_distrib]
    rw [h1, hev, inv_one]
  rw [hprod, Units.val_one, one_mul] at hfull
  have hdet := diagProd_isUnit_det m c Finset.univ
  rw [diagProd_univ] at hdet
  have hmul := congrArg (fun M => M * T m c) hfull
  rw [Matrix.nonsing_inv_mul_cancel_right _ _ hdet] at hmul
  exact hmul.symm

private lemma ray_comm (h : md R H m D') {c : Fin r → Rˣ} (hc : ∀ d ∈ D', ev c d.1 = 1)
    {w₀ : Fin n → ℤ} (hw₀ : WG.General (pts H) w₀)
    {p q : Fin n} (hpq : w₀ q < w₀ p) {y : Mat n R} (hy : WY.Ray (pts H) w₀ p q y) :
    Commute y (T m c) := by
  by_cases hy1 : y = 1
  · rw [hy1]; exact Commute.one_left _
  have hr := WG.rank_one_of_reductive (gd H) (md_irr h) (md_closed h) (red h) (torparam h) (maxt h)
  have hreg := WC.regular_central (gd H) (md_irr h) (md_closed h) (torparam h) (maxt h)
  obtain ⟨z, hz, hfix, _⟩ := hr w₀ hw₀.1 hw₀.2 p q hpq ⟨y, hy, hy1⟩
  let σ : ↥(WY.WG (gd H)) := WY.weyl (gd H) ⟨z, hz⟩
  have hσne : σ ≠ 1 := by
    intro h1
    have hact : WY.act σ ⟨w₀, hw₀.1⟩ = ⟨w₀, hw₀.1⟩ := by rw [h1, WY.act_one]
    have hcomm := (WY.act_fixed_iff (gd H) ⟨z, hz⟩ ⟨w₀, hw₀.1⟩).mp hact
    exact hpq.ne' ((hfix w₀ hw₀.1).mp hcomm)
  obtain ⟨i, j, x₀, hij, hx₀, hx₀ne, hker⟩ := WY.Cycle.detect_root hreg σ hσne
  obtain ⟨x, hx, hp, hn⟩ := WY.onWeight_pick (gd H) hx₀ hx₀ne
  obtain ⟨RL⟩ := WY.rank_line (gd H) (md_irr h) (md_closed h) (torparam h) (maxt h) hr hx hp hij hn
  have himp : ∀ u, WY.co (pts H) u → u p = u q → u i = u j := by
    intro u hu heq
    have hcomm := (hfix u hu).mpr heq
    have hact := (WY.act_fixed_iff (gd H) ⟨z, hz⟩ ⟨u, hu⟩).mpr hcomm
    exact sub_eq_zero.mp (hker ⟨u, hu⟩ hact)
  have hrw_ne : RL.w p ≠ RL.w q := fun heq => RL.pos.ne' (himp RL.w RL.cw heq)
  have hiff : ∀ u, WY.co (pts H) u → (u p = u q ↔ u i = u j) := by
    intro u hu
    refine ⟨himp u hu, fun hij' => ?_⟩
    let v : Fin n → ℤ := (RL.w p - RL.w q) • u + (-(u p - u q)) • RL.w
    have hv : WY.co (pts H) v :=
      (gd H).co_add ((gd H).co_zsmul _ hu) ((gd H).co_zsmul _ RL.cw)
    have hvpq : v p = v q := by
      simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hvij := himp v hv hvpq
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hvij
    have hmul : (u p - u q) * (RL.w i - RL.w j) = 0 := by
      linear_combination -hvij + (RL.w p - RL.w q) * hij'
    have hdiff : RL.w i - RL.w j ≠ 0 := by have := RL.pos; omega
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff)
  have hfix_y : WG.fixed {v | WY.co (pts H) v ∧ v i = v j} y := by
    intro v hv
    exact hy.2.1 v ⟨hv.1, (hiff v hv.1).mpr hv.2⟩
  rcases lt_or_gt_of_ne hrw_ne with hlt | hgt
  · -- Case RL.w p < RL.w q: Lower RL.w y, flip with RL.z, use opp_scale
    have hlow : WN.Lower RL.w y := by
      intro a b hab
      by_cases heq : a = b
      · subst heq
        rw [Matrix.one_apply_eq]
        have h1 := hy.2.2 a a (by omega)
        simp only [Matrix.sub_apply, Matrix.one_apply_eq] at h1
        exact sub_eq_zero.mp h1
      · rw [Matrix.one_apply_ne heq]
        by_contra hne
        have hmove : (y - 1) a b ≠ 0 := by
          rwa [Matrix.sub_apply, Matrix.one_apply_ne heq, sub_zero]
        have hwa : w₀ b < w₀ a := (WC.moving_entry hy.2.2 hmove).1
        have hrat := WC.ray_ratio (gd H) hw₀.1 RL.cw hy.2.1 hne
        have h1 : 0 ≤ (w₀ p - w₀ q) * (RL.w a - RL.w b) :=
          mul_nonneg (by omega) (by omega)
        have h2 : (RL.w p - RL.w q) * (w₀ a - w₀ b) < 0 :=
          mul_neg_of_neg_of_pos (by omega) (by omega)
        omega
    have hflip := RL.flip_ray hy.1 hfix_y hlow
    obtain ⟨a, ha⟩ := RL.surj hflip
    have hy_opp : y = RL.opp a := by
      rw [WY.RankLine.opp, ha, ← Matrix.mul_assoc RL.z⁻¹, ← Matrix.mul_assoc RL.z⁻¹,
        Matrix.nonsing_inv_mul _ RL.detZ, Matrix.one_mul, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ RL.detZ, Matrix.mul_one]
    rw [hy_opp]
    exact rankline_opp_comm h hc RL a
  · -- Case RL.w q < RL.w p: Ray (pts H) RL.w i j y, use u_scale
    have hhi : WN.High RL.w 1 (y - 1) := by
      intro a b hab
      by_contra hne
      have hm := WC.moving_entry hy.2.2 hne
      have hrat := WC.ray_ratio (gd H) hw₀.1 RL.cw hy.2.1 hm.2.2
      have h1 : (w₀ p - w₀ q) * (RL.w a - RL.w b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      have h2 : 0 < (RL.w p - RL.w q) * (w₀ a - w₀ b) :=
        mul_pos (by omega) (by omega)
      omega
    obtain ⟨a, ha⟩ := RL.surj ⟨hy.1, hfix_y, hhi⟩
    rw [← ha]
    exact rankline_u_comm h hc RL a

omit [IsAlgClosed R] in
private lemma high_k_mul {w₀ : Fin n → ℤ} {k : ℕ} (hk : 1 ≤ k) {u y : Mat n R}
    (hu : WN.High w₀ (k : ℤ) (u - 1)) (hy : WN.High w₀ (k : ℤ) (y - 1)) :
    WN.High w₀ (k : ℤ) (u * y - 1) ∧
    ∀ a b, w₀ a - w₀ b = (k : ℤ) → (u * y) a b = u a b + y a b := by
  have hprod (a b : Fin n) (hab : w₀ a - w₀ b ≤ (k : ℤ)) :
      (u * y - 1) a b = (u - 1) a b + (y - 1) a b := by
    have hdecomp : u * y - 1 = (u - 1) + (y - 1) + (u - 1) * (y - 1) := by noncomm_ring
    rw [hdecomp, Matrix.add_apply, Matrix.add_apply]
    suffices h0 : ((u - 1) * (y - 1)) a b = 0 by rw [h0, add_zero]
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases h1 : w₀ a - w₀ l < (k : ℤ)
    · rw [hu a l h1, zero_mul]
    · have h2 : w₀ l - w₀ b < (k : ℤ) := by omega
      rw [hy l b h2, mul_zero]
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · rw [hprod a b hab.le, hu a b hab, hy a b hab, add_zero]
  · have hne : a ≠ b := fun e => by subst e; omega
    have h1 := hprod a b hab.le
    simpa only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] using h1

omit [IsAlgClosed R] in
private lemma high_k_inv {w₀ : Fin n → ℤ} {k : ℕ} (hk : 1 ≤ k) {u : Mat n R}
    (hu : WN.High w₀ (k : ℤ) (u - 1)) :
    WN.High w₀ (k : ℤ) (u⁻¹ - 1) ∧
    ∀ a b, w₀ a - w₀ b = (k : ℤ) → u⁻¹ a b = -u a b := by
  have hu1 : WN.High w₀ 1 (u - 1) := fun a b hab => hu a b (by omega)
  have hinv1 : WN.High w₀ 1 (u⁻¹ - 1) := WC.contract_inv hu1
  have hdet : IsUnit u.det := (Matrix.isUnit_iff_isUnit_det _).mp (WY.negLower.mpr hu1).unit
  have hsum (a b : Fin n) (hab : w₀ a - w₀ b ≤ (k : ℤ)) :
      (u - 1) a b + (u⁻¹ - 1) a b = 0 := by
    have hdecomp : u * u⁻¹ - 1 = (u - 1) + (u⁻¹ - 1) + (u - 1) * (u⁻¹ - 1) := by noncomm_ring
    have h0 : (u * u⁻¹ - 1) a b = 0 := by
      rw [Matrix.mul_nonsing_inv _ hdet, sub_self, Matrix.zero_apply]
    rw [hdecomp, Matrix.add_apply, Matrix.add_apply] at h0
    have hmul : ((u - 1) * (u⁻¹ - 1)) a b = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases h1 : w₀ a - w₀ l < (k : ℤ)
      · rw [hu a l h1, zero_mul]
      · have h2 : w₀ l - w₀ b < 1 := by omega
        rw [hinv1 l b h2, mul_zero]
    rw [hmul, add_zero] at h0
    exact h0
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · have h1 := hsum a b hab.le
    rw [hu a b hab, zero_add] at h1
    exact h1
  · have hne : a ≠ b := fun e => by subst e; omega
    have h1 := hsum a b hab.le
    simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h1
    exact eq_neg_of_add_eq_zero_right h1

private lemma high_d_step {d : Fin n → ℤ} {u u₁ : Mat n R}
    (hu : WN.High d 0 u) (hu1 : u₁ ∈ pts H)
    (heq : ∀ p q, (u₁ - 1) p q = if d p = d q then (u - 1) p q else 0) :
    WN.High d 1 (u * u₁⁻¹ - 1) := by
  have hentry (p q : Fin n) : u₁ p q = if d p = d q then u p q else 0 := by
    have h1 := heq p q
    by_cases hpq : p = q
    · subst hpq
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte] at h1 ⊢
      exact sub_left_inj.mp h1
    · simpa only [Matrix.sub_apply, Matrix.one_apply_ne hpq, sub_zero] using h1
  have hblk : WG.block d u₁ := fun p q hpq => by rw [hentry, ite_eq_right hpq]
  have hdet1 : IsUnit u₁.det := (gd H).det hu1
  have hblki : WG.block d u₁⁻¹ := by
    have hf : WG.fixed {d} u₁ := fun v hv => (Set.mem_singleton_iff.mp hv).symm ▸ hblk
    exact WY.fix_inv hf hdet1 d rfl
  intro p q hpq
  rw [Matrix.sub_apply, sub_eq_zero]
  by_cases hlt : d p < d q
  · have hne : p ≠ q := fun e => hlt.ne (congrArg d e)
    rw [Matrix.one_apply_ne hne, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hdl : d l = d q
    · rw [hu p l (by omega), zero_mul]
    · rw [hblki l q hdl, mul_zero]
  · have hd : d p = d q := by omega
    rw [← Matrix.mul_nonsing_inv _ hdet1, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hdl : d l = d q
    · rw [hentry p l, ite_eq_left (hd.trans hdl.symm)]
    · rw [hblki l q hdl, mul_zero, mul_zero]

private lemma unip_comm (h : md R H m D') {c : Fin r → Rˣ} (hc : ∀ d ∈ D', ev c d.1 = 1)
    {w₀ : Fin n → ℤ} (hw₀ : WG.General (pts H) w₀) :
    ∀ u ∈ pts H, WN.High w₀ 1 (u - 1) → Commute u (T m c) := by
  let t₀ := T m c
  have hcomm_inv : ∀ {x : Mat n R}, x ∈ pts H → Commute x t₀ → Commute x⁻¹ t₀ := by
    intro x hx hcx
    have hdet := (gd H).det hx
    change x⁻¹ * t₀ = t₀ * x⁻¹
    calc
      x⁻¹ * t₀ = x⁻¹ * (t₀ * x) * x⁻¹ := by
        rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
      _ = x⁻¹ * (x * t₀) * x⁻¹ := by rw [hcx.eq]
      _ = t₀ * x⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  let M : ℕ := Finset.univ.sup (fun p : Fin n × Fin n => (w₀ p.1 - w₀ p.2).toNat) + 1
  suffices hback : ∀ d : ℕ, d ≤ M → ∀ u ∈ pts H,
      WN.High w₀ ((M - d : ℕ) : ℤ) (u - 1) → (1 ≤ M - d) → Commute u t₀ by
    intro u hu hhi
    have h1 : M - (M - 1) = 1 := by omega
    refine hback (M - 1) (by omega) u hu ?_ (by omega)
    simpa [h1] using hhi
  intro d
  induction d with
  | zero =>
    intro _ u _ hhi _
    have hu1 : u = 1 := by
      ext a b
      have hlt : w₀ a - w₀ b < (M : ℤ) := by
        have hle : (w₀ a - w₀ b).toNat ≤ M - 1 := by
          simpa [M] using Finset.le_sup (f := fun p : Fin n × Fin n => (w₀ p.1 - w₀ p.2).toNat)
            (Finset.mem_univ (a, b))
        omega
      exact sub_eq_zero.mp (hhi a b (by simpa using hlt))
    rw [hu1]; exact Commute.one_left _
  | succ d ih =>
    intro hdle
    let k : ℕ := M - (d + 1)
    have hk_succ : M - d = k + 1 := by omega
    have hUk1 : ∀ u ∈ pts H, WN.High w₀ ((k + 1 : ℕ) : ℤ) (u - 1) → Commute u t₀ := by
      intro u hu hhi
      exact ih (by omega) u hu (by rw [hk_succ]; exact hhi) (by omega)
    intro u hu hhi hk1
    let slice (x : Mat n R) : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p => w₀ p.1 - w₀ p.2 = (k : ℤ) ∧ x p.1 p.2 ≠ 0)
    -- Strong induction on (slice u).card
    suffices hcard : ∀ s : ℕ, ∀ x ∈ pts H, WN.High w₀ (k : ℤ) (x - 1) →
        (slice x).card = s → Commute x t₀ from hcard _ u hu hhi rfl
    intro s
    induction s using Nat.strong_induction_on with
    | ind s ihs =>
      intro x hx hxh hxc
      by_contra hnc
      have hne_slice : (slice x).Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty] at hempty
        apply hnc
        apply hUk1 x hx
        intro a b hab
        by_cases heq : w₀ a - w₀ b = (k : ℤ)
        · have hab_ne : a ≠ b := fun e => by subst e; omega
          rw [Matrix.sub_apply, Matrix.one_apply_ne hab_ne, sub_zero]
          by_contra hnz
          have hmem : (a, b) ∈ slice x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, hnz⟩
          rw [hempty] at hmem
          exact Finset.notMem_empty _ hmem
        · exact hxh a b (by omega)
      obtain ⟨⟨i, j⟩, hij_mem⟩ := hne_slice
      have hij_eq : w₀ i - w₀ j = (k : ℤ) := (Finset.mem_filter.mp hij_mem).2.1
      have hij_lt : w₀ j < w₀ i := by omega
      let V₀ : Submodule ℤ (WY.coSubmodule (gd H)) := LinearMap.ker (WY.Cycle.diff (gd H) i j)
      obtain ⟨v, hv, hv_sep⟩ := WY.Cycle.choose_separator V₀
      have hv_eq : v.val i = v.val j := sub_eq_zero.mp hv
      let ratio : Fin n × Fin n → ℚ :=
        fun p => ((v.val p.1 - v.val p.2 : ℤ) : ℚ) / ((w₀ p.1 - w₀ p.2 : ℤ) : ℚ)
      let allRatios : Finset ℚ := Finset.univ.image ratio
      let filt (y : Mat n R) : Finset ℚ :=
        allRatios.filter (fun q => ∃ p ∈ WC.moves y, ratio p ≤ q)
      -- Inner induction on (filt y).card
      suffices hinner : ∀ m' : ℕ, ∀ y ∈ pts H, WN.High w₀ (k : ℤ) (y - 1) →
          slice y = slice x → ¬ Commute y t₀ → (filt y).card = m' → False from
        hinner _ x hx hxh rfl hnc rfl
      intro m'
      induction m' using Nat.strong_induction_on with
      | ind m' ihm =>
        intro y hy hyh hys hync hym
        have hy1 : y ≠ 1 := fun e => hync (e ▸ Commute.one_left _)
        have hyh1 : WN.High w₀ 1 (y - 1) := fun a b hab => hyh a b (by omega)
        obtain ⟨a, b, ha, hd0, r₀, s₀, hrs0, hds0⟩ := WC.first_step hyh1 hy1 v.val
        let dfun : Fin n → ℤ := a • v.val + b • w₀
        have hdf : WY.co (pts H) dfun :=
          (gd H).co_add ((gd H).co_zsmul a v.property) ((gd H).co_zsmul b hw₀.1)
        let u₁ := WC.ray dfun y 0
        have hu₁_mem : u₁ ∈ pts H := WC.ray_limit (gd H) (md_closed h) hdf hy hd0
        have hu₁_entry : ∀ p q, (u₁ - 1) p q = if dfun p = dfun q then (y - 1) p q else 0 :=
          WC.ray_entry hd0
        have hu₁_hk : WN.High w₀ (k : ℤ) (u₁ - 1) := by
          intro p q hpq
          rw [hu₁_entry, hyh p q hpq, ite_self]
        have hu₁_inv_mem : u₁⁻¹ ∈ pts H := ((gd H).group _ hu₁_mem).2.1
        have hu₁_inv := high_k_inv hk1 hu₁_hk
        let u₂ := y * u₁⁻¹
        have hu₂_mem : u₂ ∈ pts H := ((gd H).group _ hy).2.2 _ hu₁_inv_mem
        have hu₂_pair := high_k_mul hk1 hyh hu₁_inv.1
        have hu₂_hk : WN.High w₀ (k : ℤ) (u₂ - 1) := hu₂_pair.1
        have hy_eq : u₂ * u₁ = y := Matrix.nonsing_inv_mul_cancel_right _ _ ((gd H).det hu₁_mem)
        -- Describe slice u₁ and slice u₂
        have hslice_u1 (p : Fin n × Fin n) :
            p ∈ slice u₁ ↔ p ∈ slice y ∧ dfun p.1 = dfun p.2 := by
          simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hw, hnz⟩
            have hne : p.1 ≠ p.2 := fun e => by rw [e, sub_self] at hw; omega
            have h1 := hu₁_entry p.1 p.2
            simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h1
            rw [h1] at hnz
            split_ifs at hnz with hdp
            · exact ⟨⟨hw, hnz⟩, hdp⟩
            · exact (hnz rfl).elim
          · rintro ⟨⟨hw, hnz⟩, hdp⟩
            have hne : p.1 ≠ p.2 := fun e => by rw [e, sub_self] at hw; omega
            have h1 := hu₁_entry p.1 p.2
            simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h1
            rw [h1, ite_eq_left hdp]
            exact ⟨hw, hnz⟩
        have hslice_u2 (p : Fin n × Fin n) :
            p ∈ slice u₂ ↔ p ∈ slice y ∧ dfun p.1 ≠ dfun p.2 := by
          simp only [slice, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hw, hnz⟩
            have hne : p.1 ≠ p.2 := fun e => by rw [e, sub_self] at hw; omega
            have hadd := hu₂_pair.2 p.1 p.2 hw
            have hneg := hu₁_inv.2 p.1 p.2 hw
            have h1 := hu₁_entry p.1 p.2
            simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h1
            change (y * u₁⁻¹) p.1 p.2 ≠ 0 at hnz
            rw [hadd, hneg, h1] at hnz
            split_ifs at hnz with hdp
            · exact (hnz (add_neg_cancel _)).elim
            · rw [neg_zero, add_zero] at hnz
              exact ⟨⟨hw, hnz⟩, hdp⟩
          · rintro ⟨⟨hw, hnz⟩, hdp⟩
            refine ⟨hw, ?_⟩
            have hne : p.1 ≠ p.2 := fun e => by rw [e, sub_self] at hw; omega
            have hadd := hu₂_pair.2 p.1 p.2 hw
            have hneg := hu₁_inv.2 p.1 p.2 hw
            have h1 := hu₁_entry p.1 p.2
            simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h1
            change (y * u₁⁻¹) p.1 p.2 ≠ 0
            rw [hadd, hneg, h1, ite_eq_right hdp, neg_zero, add_zero]
            exact hnz
        have hsub1 : slice u₁ ⊆ slice y := fun p hp => (hslice_u1 p).mp hp |>.1
        have hsub2 : slice u₂ ⊆ slice y := fun p hp => (hslice_u2 p).mp hp |>.1
        by_cases h1empty : slice u₁ = ∅
        · -- Subcase 4a: slice u₁ = ∅, so u₁ ∈ U_{k+1} ⊆ Z_H, recurse on u₂
          have hu₁_comm : Commute u₁ t₀ := by
            apply hUk1 u₁ hu₁_mem
            intro p q hpq
            by_cases heq : w₀ p - w₀ q = (k : ℤ)
            · have hne : p ≠ q := fun e => by subst e; omega
              rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
              by_contra hnz
              have hmem : (p, q) ∈ slice u₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, hnz⟩
              rw [h1empty] at hmem
              exact Finset.notMem_empty _ hmem
            · exact hu₁_hk p q (by omega)
          have hu₂_nc : ¬ Commute u₂ t₀ := fun hc2 =>
            hync (hy_eq ▸ hc2.mul_left hu₁_comm)
          have hsu2 : slice u₂ = slice x := by
            rw [← hys]
            ext p
            rw [hslice_u2]
            refine ⟨fun h => h.1, fun hp => ⟨hp, fun hdp => ?_⟩⟩
            have hmem : p ∈ slice u₁ := (hslice_u1 p).mpr ⟨hp, hdp⟩
            rw [h1empty] at hmem
            exact Finset.notMem_empty _ hmem
          have hdu2 : WN.High dfun 1 (u₂ - 1) := high_d_step hd0 hu₁_mem hu₁_entry
          let q₀ : ℚ := -(b : ℚ) / (a : ℚ)
          have haq : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha
          have hp0_mem : (r₀, s₀) ∈ WC.moves y := WC.mem_moves.mpr hrs0
          have hp0_w : (0 : ℚ) < ((w₀ r₀ - w₀ s₀ : ℤ) : ℚ) := by
            have := (WC.moving_entry hyh1 hrs0).1
            exact_mod_cast (show 0 < w₀ r₀ - w₀ s₀ by omega)
          have hq0_eq : ratio (r₀, s₀) = q₀ := by
            simp only [ratio, q₀]
            rw [div_eq_div_iff hp0_w.ne' haq.ne']
            have h0 : a * (v.val r₀ - v.val s₀) + b * (w₀ r₀ - w₀ s₀) = 0 := by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hds0
              linarith
            have h0q : (a : ℚ) * ((v.val r₀ - v.val s₀ : ℤ) : ℚ) +
                (b : ℚ) * ((w₀ r₀ - w₀ s₀ : ℤ) : ℚ) = 0 := by exact_mod_cast h0
            linarith
          have hq0_in_y : q₀ ∈ filt y := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(r₀, s₀), Finset.mem_univ _, hq0_eq⟩,
              ⟨(r₀, s₀), hp0_mem, hq0_eq.le⟩⟩
          have hu2_gt : ∀ p ∈ WC.moves u₂, q₀ < ratio p := by
            intro p hp
            have hmu := WC.mem_moves.mp hp
            have hu2h1 : WN.High w₀ 1 (u₂ - 1) := fun r s hrs => hu₂_hk r s (by omega)
            have hwp : (0 : ℚ) < ((w₀ p.1 - w₀ p.2 : ℤ) : ℚ) := by
              have := (WC.moving_entry hu2h1 hmu).1
              exact_mod_cast (show 0 < w₀ p.1 - w₀ p.2 by omega)
            have hdp : 0 < dfun p.1 - dfun p.2 := by
              by_contra! hle
              exact hmu (hdu2 p.1 p.2 (by omega))
            have hdp' : 0 < a * (v.val p.1 - v.val p.2) + b * (w₀ p.1 - w₀ p.2) := by
              simp only [dfun, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdp
              linarith
            have hdpq : (0 : ℚ) < (a : ℚ) * ((v.val p.1 - v.val p.2 : ℤ) : ℚ) +
                (b : ℚ) * ((w₀ p.1 - w₀ p.2 : ℤ) : ℚ) := by exact_mod_cast hdp'
            simp only [ratio, q₀]
            rw [div_lt_div_iff₀ haq hwp]
            linarith
          have hfilt_sub : filt u₂ ⊆ filt y := by
            intro q hq
            obtain ⟨hqa, p, hp, hpq⟩ := Finset.mem_filter.mp hq
            refine Finset.mem_filter.mpr ⟨hqa, (r₀, s₀), hp0_mem, ?_⟩
            rw [hq0_eq]
            exact (hu2_gt p hp).le.trans hpq
          have hq0_not_u2 : q₀ ∉ filt u₂ := by
            intro hq
            obtain ⟨_, p, hp, hpq⟩ := Finset.mem_filter.mp hq
            exact (hu2_gt p hp).not_ge hpq
          have hlt_card : (filt u₂).card < m' := by
            rw [← hym]
            exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨hfilt_sub, fun he => hq0_not_u2 (he ▸ hq0_in_y)⟩)
          exact ihm _ hlt_card u₂ hu₂_mem hu₂_hk hsu2 hu₂_nc rfl
        · by_cases h1full : slice u₁ = slice y
          · -- Subcase 4c: slice u₁ = slice y, so u₂ ∈ U_{k+1} ⊆ Z_H, u₁ is a Ray!
            have h2empty : slice u₂ = ∅ := by
              ext p
              simp only [Finset.notMem_empty, iff_false]
              intro hp
              obtain ⟨hpy, hdp⟩ := (hslice_u2 p).mp hp
              rw [← h1full] at hpy
              exact hdp ((hslice_u1 p).mp hpy).2
            have hu₂_comm : Commute u₂ t₀ := by
              apply hUk1 u₂ hu₂_mem
              intro p q hpq
              by_cases heq : w₀ p - w₀ q = (k : ℤ)
              · have hne : p ≠ q := fun e => by subst e; omega
                rw [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero]
                by_contra hnz
                have hmem : (p, q) ∈ slice u₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq, hnz⟩
                rw [h2empty] at hmem
                exact Finset.notMem_empty _ hmem
              · exact hu₂_hk p q (by omega)
            have hu₁_nc : ¬ Commute u₁ t₀ := fun hc1 =>
              hync (hy_eq ▸ hu₂_comm.mul_left hc1)
            have hij_u1 : (i, j) ∈ slice u₁ := by rw [h1full, hys]; exact hij_mem
            have hdij : dfun i = dfun j := ((hslice_u1 (i, j)).mp hij_u1).2
            have hb0 : b = 0 := by
              simp only [dfun, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hdij
              have : b * (w₀ i - w₀ j) = 0 := by
                linear_combination hdij - a * hv_eq
              rw [hij_eq] at this
              exact (mul_eq_zero.mp this).resolve_right (by omega)
            have hblk_v : WG.block v.val u₁ := by
              intro p q hpq
              have hne : p ≠ q := fun e => hpq (congrArg v.val e)
              have h1 := hu₁_entry p q
              simp only [Matrix.sub_apply, Matrix.one_apply_ne hne, sub_zero] at h1
              rw [h1, ite_eq_right]
              intro hd
              simp only [dfun, hb0, zero_smul, add_zero, Pi.smul_apply, smul_eq_mul] at hd
              exact hpq (mul_left_cancel₀ ha.ne' hd)
            have hfix_u1 : WG.fixed {v' | WY.co (pts H) v' ∧ v' i = v' j} u₁ := by
              intro v' hv' p q hpq
              apply hblk_v p q
              intro hv_pq
              exact hpq (hv_sep p q hv_pq ⟨v', hv'.1⟩ (sub_eq_zero.mpr hv'.2))
            have hray : WY.Ray (pts H) w₀ i j u₁ :=
              ⟨hu₁_mem, hfix_u1, fun p q hpq => hu₁_hk p q (by omega)⟩
            exact hu₁_nc (ray_comm h hc hw₀ hij_lt hray)
          · -- Subcase 4b: ∅ ≠ slice u₁ ⊊ slice y, so both u₁ and u₂ have strictly smaller slice
            have h1_lt : (slice u₁).card < s := by
              rw [← hxc, ← hys]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, h1full⟩)
            have h2_ne : slice u₂ ≠ slice y := by
              intro h2full
              obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr h1empty
              have hp1 := (hslice_u1 p).mp hp
              have hp2 := (hslice_u2 p).mp (h2full.symm ▸ hp1.1)
              exact hp2.2 hp1.2
            have h2_lt : (slice u₂).card < s := by
              rw [← hxc, ← hys]
              exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub2, h2_ne⟩)
            have hc1 : Commute u₁ t₀ := ihs _ h1_lt u₁ hu₁_mem hu₁_hk rfl
            have hc2 : Commute u₂ t₀ := ihs _ h2_lt u₂ hu₂_mem hu₂_hk rfl
            exact hync (hy_eq ▸ hc2.mul_left hc1)

end CenterProof
end CenterChar

/-- Characteristic-free center characterization over any algebraically closed field `R`. -/
theorem central_torus_of_eval_roots_eq_one
    (n r : ℕ) (R : Type) [Field R] [IsAlgClosed R]
    (H : Subgroup (Mat n R)ˣ) (m : Fin n → X r) (D' : Finset (X r × X r))
    (hmd : md R H m D') (c : Fin r → Rˣ) (hc : ∀ d ∈ D', ev c d.1 = 1) :
    ∀ x ∈ H, T m c * x.val = x.val * T m c := by
  open CenterChar LiuWeyl in
  let t₀ := T m c
  have ht₀_diag : WY.diag t₀ := fun a b hab => Matrix.diagonal_apply_ne _ hab
  obtain ⟨w₀, hw₀⟩ := WC.exists_general (gd H)
  have hcell : ∀ g ∈ pts H, WN.OpenCell w₀ g → Commute g t₀ := by
    intro g hg hopen
    obtain ⟨p, u, hp, hu, hph, hul, rfl⟩ := WG.gauss (gd H) (md_closed hmd) hw₀.1 hg hopen
    have hu_hi : WN.High (-w₀) 1 (u - 1) := by
      intro a b hab
      simp only [Pi.neg_apply] at hab
      rw [Matrix.sub_apply, sub_eq_zero]
      exact hul a b (by omega)
    have hcu : Commute u t₀ := unip_comm hmd hc (WC.general_neg (gd H) hw₀) u hu hu_hi
    let q := WC.ray w₀ p 0
    have hq : WY.T (pts H) q := WC.ray_diag (gd H) (md_closed hmd) (torparam hmd) (maxt hmd)
      hw₀.1 hw₀.2 hp hph
    have hq_inv : WY.T (pts H) q⁻¹ := ((WG.tor_group (gd H)).group _ hq).2.1
    have hp1_mem : p * q⁻¹ ∈ pts H := ((gd H).group _ hp).2.2 _ hq_inv.1
    have hp1_hi : WN.High w₀ 1 (p * q⁻¹ - 1) := by
      intro a b hab
      rw [Matrix.sub_apply, ← Matrix.mul_nonsing_inv _ ((gd H).det hq.1), sub_eq_zero]
      have he : p a b = q a b := by
        change _ = p a b * (0 : R) ^ (w₀ a - w₀ b).toNat
        rw [Int.toNat_eq_zero.mpr (by omega), pow_zero, mul_one]
      rw [WY.diag_eq hq_inv.2, Matrix.mul_diagonal, Matrix.mul_diagonal, he]
    have hcp1 : Commute (p * q⁻¹) t₀ := unip_comm hmd hc hw₀ _ hp1_mem hp1_hi
    have hcq : Commute q t₀ := by
      change q * t₀ = t₀ * q
      rw [WY.diag_eq hq.2, WY.diag_eq ht₀_diag, Matrix.diagonal_mul_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1; funext a; exact mul_comm _ _
    have hcp : Commute p t₀ := by
      have hp_eq : p * q⁻¹ * q = p := Matrix.nonsing_inv_mul_cancel_right _ _ ((gd H).det hq.1)
      rw [← hp_eq]
      exact hcp1.mul_left hcq
    exact hcp.mul_left hcu
  have hcell_ne : ¬ WG.zero (pts H) (WN.cellPoly w₀ 1) := by
    intro hz
    have h1 := hz 1 (gd H).one
    rw [← WG.ev_self, WG.minor_ev, WN.minor_one] at h1
    exact one_ne_zero h1
  intro x hx
  symm
  ext i j
  let f : WG.P R n := MvPolynomial.C (t₀ j j - t₀ i i) * MvPolynomial.X (i, j)
  have hf_eval (g : Mat n R) :
      MvPolynomial.eval (WG.coords g) f = (g * t₀ - t₀ * g) i j := by
    simp only [f, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, WG.coords, Matrix.sub_apply]
    conv_rhs => rw [WY.diag_eq ht₀_diag]
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    ring
  have hprod_zero : WG.zero (pts H) (WN.cellPoly w₀ 1 * f) := by
    intro g hg
    rw [map_mul, hf_eval]
    by_cases hopen : WN.OpenCell w₀ g
    · rw [(hcell g hg hopen).eq, sub_self, Matrix.zero_apply, mul_zero]
    · have h0 : WN.minor w₀ g = 0 := Classical.byContradiction fun hne => hopen (WN.minor_ne.mp hne)
      rw [← WG.ev_self, WG.minor_ev, h0, zero_mul]
  have hf_zero : WG.zero (pts H) f := (md_irr hmd _ _ hprod_zero).resolve_left hcell_ne
  have hxe := hf_zero x.val ⟨x, hx, rfl⟩
  rw [hf_eval] at hxe
  exact sub_eq_zero.mp hxe

/-- Under `md B G w D`, any `e : Fin r → ℤ` orthogonal to all roots `d.1` (`d ∈ D`)
forces every `x ∈ G` to vanish on entries `(i, j)` with `pair (w i) e ≠ pair (w j) e`. -/
theorem central_of_orth_roots_entries
    (n r : ℕ) (B : Type) [Field B] [IsAlgClosed B]
    (G : Subgroup (Mat n B)ˣ) (w : Fin n → X r) (D : Finset (X r × X r))
    (hmd : md B G w D) (e : X r) (he : ∀ d ∈ D, pair d.1 e = 0) :
    ∀ x ∈ G, ∀ i j : Fin n, pair (w i) e ≠ pair (w j) e → x.val i j = 0 := by
  intro x hx i j hne
  by_contra hnz
  apply hne
  apply LiuWeyl.WY.zpow_eq_ext (k := B)
  intro s
  have hc : ∀ d ∈ D, ev (fun l => s ^ e l) d.1 = 1 := by
    intro d hd
    rw [CenterChar.ev_pow_eq, he d hd, zpow_zero]
  have hcomm := central_torus_of_eval_roots_eq_one n r B G w D hmd (fun l => s ^ e l) hc x hx
  have hentry := congrArg (fun M : Mat n B => M i j) hcomm
  simp only [T, Matrix.diagonal_mul, Matrix.mul_diagonal, CenterChar.ev_pow_eq] at hentry
  exact mul_right_cancel₀ hnz (hentry.trans (mul_comm _ _))

/-- Lift entry vanishing from `G ≤ GL_n(B)` defined by integral equations `S` to any
field extension `inc : B →+* E`. -/
theorem entries_zero_of_eqs
    (n r : ℕ) (B E : Type) [Field B] [IsAlgClosed B] [Field E]
    (inc : B →+* E)
    (S : Set (MvPolynomial (Z n) ℤ))
    (G : Subgroup (Mat n B)ˣ) (w : Fin n → X r) (D : Finset (X r × X r))
    (hG : ∀ g : (Mat n B)ˣ, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom B) (cd g.val g.inv) f = 0)
    (hmd : md B G w D) (e : X r) (he : ∀ d ∈ D, pair d.1 e = 0)
    (g : (Mat n E)ˣ)
    (hg : ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (cd g.val g.inv) f = 0) :
    ∀ i j : Fin n, pair (w i) e ≠ pair (w j) e → g.val i j = 0 := by
  intro i j hne
  by_contra hnz
  let _ : Algebra B E := inc.toAlgebra
  let t : E := g.val i j
  let F : Set E := insert t⁻¹ (Set.range (ICv.coord g))
  let A := Algebra.adjoin B F
  have _ : Algebra.FiniteType B A :=
    Algebra.FiniteType.adjoin_of_finite ((Set.finite_range _).insert _)
  let ι : A →+* E := A.val.toRingHom
  have hinj : Function.Injective ι := fun _ _ h => Subtype.ext h
  obtain ⟨a, ha⟩ := ICv.lift A g (fun z => Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_range_self z)))
  have hga : ICv.good S a := fun p hp => hinj (by
    rw [ICv.evmap, show ICv.mp ι a = g from ha, map_zero]
    exact hg p hp)
  obtain ⟨φ⟩ := ICv.point B A
  have hmem : ICv.mp φ a ∈ G := (hG _).mpr (ICv.go φ hga)
  have hzero : φ (a.val i j) = 0 :=
    central_of_orth_roots_entries n r B G w D hmd e he _ hmem i j hne
  let u : A := ⟨t⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  have hprod : a.val i j * u = 1 := hinj (by
    rw [map_mul, map_one]
    have hval : ι (a.val i j) = t := by
      have := congrArg (fun x : (Mat n E)ˣ => x.val i j) ha
      exact this
    rw [hval]
    exact mul_inv_cancel₀ hnz)
  have hcontr := congrArg φ hprod
  rw [map_mul, hzero, zero_mul, map_one] at hcontr
  exact zero_ne_one hcontr

/-- For `G ≤ GL_n(B)` defined by integral polynomial equations `S`, any cocharacter `e`
orthogonal to all roots `d.1` (`d ∈ D`) gives a central 1-parameter torus over EVERY
field extension `inc : B →+* E`. -/
theorem central_torus_commute_of_eqs
    (n r : ℕ) (B E : Type) [Field B] [IsAlgClosed B] [Field E]
    (inc : B →+* E)
    (S : Set (MvPolynomial (Z n) ℤ))
    (G : Subgroup (Mat n B)ˣ) (w : Fin n → X r) (D : Finset (X r × X r))
    (hG : ∀ g : (Mat n B)ˣ, g ∈ G ↔
      ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom B) (cd g.val g.inv) f = 0)
    (hmd : md B G w D) (e : X r) (he : ∀ d ∈ D, pair d.1 e = 0)
    (s : Eˣ) (g : (Mat n E)ˣ)
    (hg : ∀ f ∈ S, MvPolynomial.eval₂ (Int.castRingHom E) (cd g.val g.inv) f = 0) :
    T w (fun j => s ^ e j) * g.val = g.val * T w (fun j => s ^ e j) := by
  have hzero := entries_zero_of_eqs n r B E inc S G w D hG hmd e he g hg
  ext i j
  simp only [T, Matrix.diagonal_mul, Matrix.mul_diagonal, CenterChar.ev_pow_eq]
  by_cases h : pair (w i) e = pair (w j) e
  · rw [h, mul_comm]
  · rw [hzero i j h, mul_zero, zero_mul]

end
end V4WTDU
