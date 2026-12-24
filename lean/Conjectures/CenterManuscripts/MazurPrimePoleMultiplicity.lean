import Mathlib
import Conjectures.CenterManuscripts.MazurFivePotentialGood

/- A local pole-order obstruction for prime torsion.

We use the generic short Weierstrass identities of FiveOrbit from the
approved MazurFivePotentialGood module and its variable change equivalence.
The argument below reconstructs the order from the valuation spectrum.
The classical comparison is Silverman, Arithmetic of Elliptic Curves,
second edition, VII.2 and VII.6, Theorem 6.1. No component group theorem
or Tate uniformization is assumed. -/

namespace NodalSpectrum
open WeierstrassCurve WeierstrassCurve.Affine FiveOrbit
open scoped Classical
noncomputable section

/-- A finite positive spectrum closed under differences has no gaps. -/
theorem last_value {S : Finset ℕ} {d m : ℕ} (dp : 0 < d)
    (small : d ∈ S) (large : m ∈ S) (lo : ∀ x ∈ S, d ≤ x) (hi : ∀ x ∈ S, x ≤ m)
    (diff : ∀ x ∈ S, ∀ y ∈ S, y < x → x - y ∈ S) :
    m = S.card * d := by
  induction S using Finset.strongInductionOn generalizing m with
  | _ S ih =>
    by_cases e : d = m
    · have h : S = {d} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx => le_antisymm ((hi x hx).trans_eq e.symm) (lo x hx),
          fun a => a.symm ▸ small⟩
      simp [h,e]
    have lt := lt_of_le_of_ne (lo m large) e
    have sm : d ∈ S.erase m := Finset.mem_erase.mpr ⟨e, small⟩
    have mx : m-d ∈ S.erase m :=
      Finset.mem_erase.mpr ⟨by omega, diff m large d small lt⟩
    have t : m-d = (S.erase m).card * d := by
      refine ih _ (Finset.erase_ssubset large) sm mx
        (fun x hx => lo x (Finset.mem_of_mem_erase hx)) ?_ ?_
      · intro x hx
        obtain ⟨ne,hx'⟩ := Finset.mem_erase.mp hx
        have := lo _ (diff _ large _ hx' (lt_of_le_of_ne (hi _ hx') ne))
        omega
      · intro x hx y hy e'
        have h := Finset.mem_of_mem_erase hx
        have b := hi _ h
        have := lo y (Finset.mem_of_mem_erase hy)
        exact Finset.mem_erase.mpr
          ⟨by omega, diff _ h _ (Finset.mem_of_mem_erase hy) e'⟩
    rw [← Finset.card_erase_add_one large, Nat.succ_mul, ← t]
    omega

section Cyclic

variable {G : Type} [AddCommGroup G] {H : AddSubgroup G}

def orbit (H : AddSubgroup G) [Finite H] : Finset G :=
  (Set.toFinite (H : Set G)).toFinset.erase 0

@[simp] lemma mem_orbit [Finite H] {P : G} : P ∈ orbit H ↔ P ≠ 0 ∧ P ∈ H := by
  simp [orbit]

lemma orbit_card [Finite H] : (orbit H).card + 1 = Nat.card H := by
  let := Fintype.ofFinite ↥H
  unfold orbit
  rw [Finset.card_erase_add_one (by simp), Set.Finite.card_toFinset, Nat.card_eq_fintype_card]
  rfl

lemma negative_pair {P : G} (h : 11 ≤ addOrderOf P) : P ≠ -P := by
  intro he
  apply FiveOrbit.alive h (i := 2) (by decide) (by decide)
  rw [two_smul, ← eq_neg_iff_add_eq_zero]
  exact he

/-- Counting an invariant that separates pairs up to sign. -/
lemma count [Finite H] (hl : FiveOrbit.Long H) {B : Type} [DecidableEq B] (f : G → B)
    (sym : ∀ x ∈ orbit H, f (-x) = f x)
    (sep : ∀ x ∈ orbit H, ∀ y ∈ orbit H, f x = f y → x = y ∨ x = -y) :
    Nat.card H = ((orbit H).image f).card * 2 + 1 := by
  have card (b : B) (hb : b ∈ (orbit H).image f) :
      ((orbit H).filter (fun x => f x = b)).card = 2 := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨ne,h⟩ := mem_orbit.mp hx
    have eq : (orbit H).filter (fun y => f y = f x) = {x,-x} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun t => sep y t.1 x hx t.2, ?_⟩
      rintro (rfl|rfl)
      · exact ⟨hx,rfl⟩
      · exact ⟨mem_orbit.mpr ⟨neg_ne_zero.mpr ne,H.neg_mem h⟩,sym x hx⟩
    rw [eq,Finset.card_pair (negative_pair (hl x h ne))]
  rw [← orbit_card, Finset.card_eq_sum_card_image f (orbit H)]
  simp [Finset.sum_congr rfl card]

lemma same_subgroup [Finite H] (hp : (Nat.card H).Prime) {Q : G} (hQ : Q ∈ orbit H) :
    AddSubgroup.zmultiples Q = H := by
  let := Fintype.ofFinite ↥H
  have : Fact (Nat.card H).Prime := ⟨hp⟩
  apply AddSubgroup.eq_of_le_of_card_ge (AddSubgroup.zmultiples_le.mpr (mem_orbit.mp hQ).2)
  rw [Nat.card_zmultiples]
  apply le_of_eq
  symm
  apply addOrderOf_eq_prime _ (mem_orbit.mp hQ).1
  rw [Nat.card_eq_fintype_card]
  exact congrArg H.subtype (show Fintype.card H • (⟨Q,(mem_orbit.mp hQ).2⟩ : H) = 0 from card_nsmul_eq_zero)

lemma exists_half [Finite H] (hl : FiveOrbit.Long H) {P : G} (h : P ∈ orbit H) :
    ∃ Q ∈ orbit H, 2 • Q = P := by
  have inj : Function.Injective (fun x : H => 2 • x) := by
    intro x y hx
    apply sub_eq_zero.mp
    by_contra ne
    have nz : ((x-y : H) : G) ≠ 0 := fun h0 => ne (Subtype.ext h0)
    apply FiveOrbit.alive (hl _ (x-y).property nz) (i := 2) (by decide) (by decide)
    change 2 • x = 2 • y at hx
    exact congrArg H.subtype
      (show 2 • (x-y) = 0 by rw [smul_sub,hx,sub_self])
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective inj ⟨P,(mem_orbit.mp h).2⟩
  have e : 2 • (x : G) = P := congrArg H.subtype hx
  refine ⟨x, mem_orbit.mpr ⟨?_,x.property⟩, e⟩
  intro c
  rw [c,smul_zero] at e
  exact (mem_orbit.mp h).1 e.symm

lemma orbit_pair [Finite H] {P Q : G} (p : P ∈ orbit H) (q : Q ∈ orbit H)
    (neq : P ≠ Q) (opp : P ≠ -Q) : P + Q ∈ orbit H ∧ P - Q ∈ orbit H := by
  have a := (mem_orbit.mp p).2
  have b := (mem_orbit.mp q).2
  exact ⟨mem_orbit.mpr ⟨fun h => opp (eq_neg_of_add_eq_zero_left h), H.add_mem a b⟩,
    mem_orbit.mpr ⟨sub_ne_zero.mpr neq, H.sub_mem a b⟩⟩

lemma orbit_double [Finite H] (hl : FiveOrbit.Long H) {P : G} (h : P ∈ orbit H) :
    2 • P ∈ orbit H := by
  obtain ⟨ne,hi⟩ := mem_orbit.mp h
  exact mem_orbit.mpr ⟨FiveOrbit.alive (hl _ hi ne) (by decide) (by decide),H.nsmul_mem hi 2⟩

lemma pair_apart [Finite H] (hl : FiveOrbit.Long H) {P Q : G} (p : P ∈ orbit H)
    (q : Q ∈ orbit H) : P + Q ≠ P - Q ∧ P + Q ≠ -(P - Q) := by
  obtain ⟨ep,hp⟩ := mem_orbit.mp p
  obtain ⟨eq,hq⟩ := mem_orbit.mp q
  rw [sub_eq_add_neg,neg_add_rev,neg_neg]
  constructor
  · exact fun e => negative_pair (hl _ hq eq) (add_left_cancel e)
  · rw [add_comm P Q]
    exact fun e => negative_pair (hl _ hp ep) (add_left_cancel e)

end Cyclic


theorem spectrum {G : Type} [AddCommGroup G] {H : AddSubgroup G} [Finite H]
    (hl : FiveOrbit.Long H) (nonempty : (orbit H).Nonempty) (f : G → ℕ) (h : ℕ)
    (sym : ∀ x ∈ orbit H, f (-x) = f x)
    (sep : ∀ x ∈ orbit H, ∀ y ∈ orbit H, f x = f y → x = y ∨ x = -y)
    (pos : ∀ x ∈ orbit H, 0 < f x)
    (bd : ∀ x ∈ orbit H, 2 * f x < h)
    (gap : ∀ x ∈ orbit H, ∀ y ∈ orbit H, f y < f x →
      min (f (x+y)) (f (x-y)) = f x - f y)
    (dbl : ∀ x ∈ orbit H, f (2 • x) ≤ f x → h = 2 * f x + f (2 • x)) :
    ∃ d : ℕ, 0 < d ∧ h = Nat.card H * d := by
  let S := (orbit H).image f
  have sub (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (e : b < a) : a-b ∈ S := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hs,ht⟩ := orbit_pair hx hy (fun t => e.ne (congrArg f t.symm))
      (fun t => e.ne ((sym y hy).symm.trans (congrArg f t.symm)))
    rw [← gap x hx y hy e]
    rcases min_choice (f (x+y)) (f (x-y)) with h | h
    · rw [h]; exact Finset.mem_image_of_mem _ hs
    · rw [h]; exact Finset.mem_image_of_mem _ ht
  obtain ⟨v,hv,lo⟩ := Finset.exists_min_image (orbit H) f nonempty
  obtain ⟨x,hx,rfl⟩ := exists_half hl hv
  have eh := dbl x hx (lo _ hx)
  have small : ∀ z ∈ S, f (2 • x) ≤ z := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    exact lo _ hy
  have large : ∀ z ∈ S, z ≤ f x := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    by_contra! e
    have := small _ (sub _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hx) e)
    have := bd y hy
    omega
  have last := last_value (pos _ hv) (Finset.mem_image_of_mem _ hv)
    (Finset.mem_image_of_mem _ hx) small large sub
  refine ⟨_,pos _ hv,?_⟩
  rw [eh,count hl f sym sep,last]
  ring

/-- A nonempty subset of the nonzero orbit cannot be stable under
translation by a generator in both directions. -/
lemma propagate {G : Type} [AddCommGroup G] {H : AddSubgroup G} [Finite H]
    (hp : (Nat.card H).Prime) {B : Type} (f : G → B) (sym : ∀ x ∈ orbit H, f (-x) = f x)
    {r : B} {x : G} (hx : x ∈ orbit H) (he : f x = r)
    (move : ∀ a ∈ orbit H, ∀ b ∈ orbit H, f a = r → f b ≠ r → f (a+b) = r) :
    ∀ y ∈ orbit H, f y = r := by
  intro y hy
  by_contra ne
  have step (z : G) (hz : z ∈ orbit H) (h : f z ≠ r) (k : ℕ) :
      x + k • z ∈ orbit H ∧ f (x + k • z) = r := by
    induction k with
    | zero => simpa only [zero_smul,add_zero] using And.intro hx he
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      have b := (orbit_pair ih.1 hz (fun e => h (e ▸ ih.2))
        (fun e => h ((sym _ hz).symm.trans (e ▸ ih.2)))).1
      exact ⟨b, move _ ih.1 _ hz ih.2 h⟩
  have hmem : -x ∈ AddSubgroup.zmultiples y := by
    rw [same_subgroup hp hy]
    exact H.neg_mem (mem_orbit.mp hx).2
  obtain ⟨n,hn⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
  have kill (u : G) (e : u = -x) (h : x + u ∈ orbit H) : False :=
    (mem_orbit.mp h).1 (by rw [e,add_neg_cancel])
  cases n with
  | ofNat k => exact kill _ (by simpa using hn) (step y hy ne k).1
  | negSucc k =>
    obtain ⟨nz,hi⟩ := mem_orbit.mp hy
    have b := step (-y) (mem_orbit.mpr ⟨neg_ne_zero.mpr nz,H.neg_mem hi⟩)
      (by rwa [sym _ hy]) (k+1)
    exact kill _ (by simpa only [show Int.negSucc k = -(↑(k+1 : ℕ) : ℤ) by omega,
      neg_smul, natCast_zsmul, smul_neg] using hn) b.1


section Local

variable {p : ℕ} [Fact p.Prime]

lemma two (hp : 5 ≤ p) : ‖(2 : Padic p)‖ = 1 := by
  exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := p) (n := 2)).mpr
    ((Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega))

lemma three (hp : 5 ≤ p) : ‖(3 : Padic p)‖ = 1 := by
  exact_mod_cast (Padic.norm_natCast_eq_one_iff (p := p) (n := 3)).mpr
    ((Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega))

lemma four (hp : 5 ≤ p) : ‖(4 : Padic p)‖ = 1 := by
  rw [show (4 : Padic p) = 2^2 by norm_num, norm_pow,two hp,one_pow]

lemma addBound {x y : Padic p} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x+y‖ ≤ r :=
  (Padic.nonarchimedean x y).trans (max_le a b)

lemma addSmall {x y : Padic p} {r : ℝ} (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x+y‖ < r :=
  lt_of_le_of_lt (Padic.nonarchimedean x y) (max_lt a b)

lemma subBound {x y : Padic p} {r : ℝ} (a : ‖x‖ ≤ r) (b : ‖y‖ ≤ r) : ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact addBound a (by rwa [norm_neg])

lemma subSmall {x y : Padic p} {r : ℝ} (a : ‖x‖ < r) (b : ‖y‖ < r) : ‖x-y‖ < r := by
  rw [sub_eq_add_neg]
  exact addSmall a (by rwa [norm_neg])

lemma dominant {x y : Padic p} (h : ‖y‖ < ‖x‖) : ‖x+y‖ = ‖x‖ := by
  rw [Padic.add_eq_max_of_ne h.ne', max_eq_left h.le]

lemma unitPerturb {x y : Padic p} (h : ‖x‖ = 1) (e : ‖y‖ < 1) : ‖x+y‖ = 1 :=
  (dominant (e.trans_eq h.symm)).trans h

def G (D x : Padic p) := x^2*(3+x) + D*(1/3+x)
def U (D x : Padic p) := -4 + (D - 2*x^2 - 8/3*x)

lemma units (hp : 5 ≤ p) {D x : Padic p} (hd : ‖D‖ < 1) (hx : ‖x‖ < 1) :
    ‖3+x‖ = 1 ∧ ‖(1/3:Padic p)+x‖ = 1 ∧ ‖U D x‖ = 1 := by
  refine ⟨unitPerturb (three hp) hx, unitPerturb ?_ hx,
    unitPerturb (by rw [norm_neg, four hp]) ?_⟩
  · rw [norm_div,norm_one,three hp,div_one]
  · apply subSmall (subSmall hd ?_)
    · rw [norm_mul,norm_div,show (8:Padic p) = 2^3 by norm_num,norm_pow,two hp,
        three hp,one_pow,div_one,one_mul]
      exact hx
    · rw [norm_mul,two hp,one_mul,norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hx (by decide)

lemma dupBound (hp : 5 ≤ p) {D x z : Padic p} (hd : ‖D‖ < 1)
    (ne : D ≠ 0) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1)
    (dup : 4 * G D x * z = x^4 + D*U D x) :
    ‖D‖ < ‖x‖^2 ∧ ‖G D x‖ = ‖x‖^2 := by
  obtain ⟨h₁,h₂,h₃⟩ := units hp hd hx
  have a : ‖x^2*(3+x)‖ = ‖x‖^2 := by rw [norm_mul,norm_pow,h₁,mul_one]
  have b : ‖D*(1/3+x)‖ = ‖D‖ := by rw [norm_mul,h₂,mul_one]
  suffices e : ‖D‖ < ‖x‖^2 from ⟨e,(dominant (by rw [a,b]; exact e)).trans a⟩
  by_contra! h
  have g : ‖G D x‖ ≤ ‖D‖ := addBound (a.trans_le h) b.le
  have hfour : ‖x^4‖ < ‖D‖ := by
    rw [norm_pow,show 4 = 2+2 from rfl,pow_add]
    calc
      _ ≤ ‖D‖ * ‖x‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ < _ := mul_lt_of_lt_one_right (norm_pos_iff.mpr ne)
        (pow_lt_one₀ (norm_nonneg _) hx (by decide))
  have sm : ‖4 * G D x * z‖ < ‖D‖ := by
    rw [norm_mul,norm_mul,four hp,one_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right g (norm_nonneg _))
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr ne) hz)
  have e : ‖D*U D x‖ = ‖D‖ := by rw [norm_mul,h₃,mul_one]
  rw [dup,add_comm,dominant (hfour.trans_eq e.symm),e] at sm
  exact (lt_irrefl _ sm)

lemma pairNorm (hp : 5 ≤ p) {D x y z w : Padic p}
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1)
    (bx : ‖D‖ < ‖x‖^2) (by' : ‖D‖ < ‖y‖^2)
    (eq : (x-y)^2 * (z+w) = 2 * ((6+(x+y))*(x*y) + D*((2/3)+(x+y)))) :
    ‖x‖ ≠ ‖y‖ ∧ (max ‖x‖ ‖y‖)^2 * ‖z+w‖ = ‖x‖*‖y‖ := by
  have b : ‖D‖ < ‖x‖*‖y‖ := by
    rw [sq] at bx by'
    rcases le_total ‖x‖ ‖y‖ with t|t
    · exact bx.trans_le (mul_le_mul_of_nonneg_left t (norm_nonneg _))
    · exact by'.trans_le (mul_le_mul_of_nonneg_right t (norm_nonneg _))
  have six : ‖(6:Padic p)‖ = 1 := by
    rw [show (6:Padic p) = 2*3 by norm_num,norm_mul,two hp,three hp,one_mul]
  have a : ‖(6+(x+y))*(x*y)‖ = ‖x‖*‖y‖ := by
    rw [norm_mul,unitPerturb six (addSmall hx hy),one_mul,norm_mul]
  have c : ‖D*(2/3+(x+y))‖ = ‖D‖ := by
    rw [norm_mul,unitPerturb (by rw [norm_div,two hp,three hp,div_one]) (addSmall hx hy),mul_one]
  have r := congrArg (fun t : Padic p => ‖t‖) eq
  change ‖(x-y)^2 * (z+w)‖ = ‖2 * _‖ at r
  rw [norm_mul,norm_pow,norm_mul,two hp,one_mul,dominant (c.trans_lt (b.trans_eq a.symm)),a] at r
  have ne : ‖x‖ ≠ ‖y‖ := by
    intro e
    have f := subBound (x := x) (y := y) le_rfl e.ge
    have l : ‖x-y‖^2 * ‖z+w‖ < ‖x‖^2 :=
      lt_of_le_of_lt
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) f _) (norm_nonneg _))
        (mul_lt_of_lt_one_right ((norm_nonneg D).trans_lt bx) (addSmall hz hw))
    rw [r,← e,sq] at l
    exact lt_irrefl _ l
  have diff : ‖x-y‖ = max ‖x‖ ‖y‖ := by
    rw [sub_eq_add_neg, Padic.add_eq_max_of_ne (by rwa [norm_neg]),norm_neg]
  exact ⟨ne, by rwa [diff] at r⟩

def depth (x : Padic p) : ℕ := x.valuation.toNat
def scale (p : ℕ) := (p : ℝ)⁻¹

lemma antitoneScale (p : ℕ) [Fact p.Prime] : StrictAnti (fun n : ℕ => scale p ^ n) := by
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt
  exact pow_right_strictAnti₀ (by unfold scale; positivity) (inv_lt_one_of_one_lt₀ hp)

lemma byDepth {x : Padic p} (hx : ‖x‖ < 1) (ne : x ≠ 0) : ‖x‖ = scale p ^ depth x := by
  have h := (Padic.norm_le_one_iff_val_nonneg x).mp hx.le
  rw [Padic.norm_eq_zpow_neg_valuation ne,zpow_neg,scale,inv_pow,← zpow_natCast,depth,
    Int.toNat_of_nonneg h]

lemma deep {x : Padic p} (hx : ‖x‖ < 1) (ne : x ≠ 0) : 0 < depth x := by
  by_contra! e
  rw [byDepth hx ne,show depth x = 0 by omega,pow_zero] at hx
  exact lt_irrefl _ hx

lemma below {D x : Padic p} (hd : ‖D‖ < 1) (nd : D ≠ 0)
    (hx : ‖x‖ < 1) (nx : x ≠ 0) (e : ‖D‖ < ‖x‖^2) : 2 * depth x < depth D := by
  rw [byDepth hd nd,byDepth hx nx,← pow_mul,mul_comm (depth x)] at e
  exact (antitoneScale p).lt_iff_gt.mp e

lemma pairDepth {x y z w : Padic p} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) (nx : x ≠ 0) (ny : y ≠ 0) (nz : z ≠ 0) (nw : w ≠ 0)
    (ne : ‖z‖ ≠ ‖w‖)
    (eq : (max ‖x‖ ‖y‖)^2 * ‖z+w‖ = ‖x‖*‖y‖) (lt : depth y < depth x) :
    min (depth z) (depth w) = depth x - depth y := by
  have hs := antitoneScale p
  have le : ‖x‖ < ‖y‖ := by rw [byDepth hx nx,byDepth hy ny]; exact hs lt
  have mm : max ‖z‖ ‖w‖ = scale p ^ min (depth z) (depth w) := by
    rw [byDepth hz nz,byDepth hw nw]
    exact hs.antitone.map_min.symm
  rw [max_eq_right le.le,Padic.add_eq_max_of_ne ne,mm,byDepth hx nx,byDepth hy ny,← pow_mul,
    ← pow_add, ← pow_add] at eq
  have : depth y * 2 + min (depth z) (depth w) = depth x + depth y := hs.injective eq
  omega

lemma dupDepth (hp : 5 ≤ p) {D x z : Padic p} (hd : ‖D‖ < 1) (nd : D ≠ 0)
    (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) (nx : x ≠ 0) (nz : z ≠ 0)
    (dup : 4 * G D x * z = x^4 + D*U D x) (le : depth z ≤ depth x) :
    depth D = 2 * depth x + depth z := by
  have e : ‖4 * G D x * z‖ = ‖x‖^2 * ‖z‖ := by
    rw [norm_mul,norm_mul,four hp,one_mul,(dupBound hp hd nd hx hz dup).2]
  have hs := antitoneScale p
  have lt : ‖x^4‖ < ‖4 * G D x * z‖ := by
    rw [e,norm_pow,byDepth hx nx,byDepth hz nz,← pow_mul,← pow_mul,← pow_add]
    apply hs
    have := deep hx nx
    omega
  have he : 4 * G D x * z + -(x^4) = D * U D x := by rw [dup]; ring
  have hb := dominant (y := -(x^4)) (by rwa [norm_neg] : ‖-(x^4)‖ < ‖4 * G D x * z‖)
  rw [he, norm_mul, (units hp hd hx).2.2, mul_one, e, byDepth hd nd,
    byDepth hx nx,byDepth hz nz, ← pow_mul, ← pow_add, mul_comm (depth x)] at hb
  exact hs.injective hb

lemma localSpectrum (hp : 5 ≤ p) {A : Type} [AddCommGroup A] {H : AddSubgroup A}
    [Finite H] (hl : FiveOrbit.Long H) (nonempty : (orbit H).Nonempty)
    (D : Padic p) (hd : ‖D‖ < 1) (nd : D ≠ 0)
    (x : A → Padic p) (hs : ∀ i ∈ orbit H, ‖x i‖ < 1)
    (sy : ∀ i ∈ orbit H, x (-i) = x i)
    (dup : ∀ i ∈ orbit H, 4 * G D (x i) * x (2 • i) = (x i)^4 + D*U D (x i))
    (pair : ∀ i ∈ orbit H, ∀ j ∈ orbit H, i ≠ j → i ≠ -j →
      (x i-x j)^2 * (x (i+j) + x (i-j)) =
        2 * ((6+(x i+x j))*(x i*x j) + D*((2/3)+(x i+x j)))) :
    ∃ d : ℕ, 0 < d ∧ depth D = Nat.card H * d := by
  have b (i : A) (hi : i ∈ orbit H) : ‖D‖ < ‖x i‖^2 :=
    (dupBound hp hd nd (hs _ hi) (hs _ (orbit_double hl hi)) (dup i hi)).1
  have nz (i : A) (hi : i ∈ orbit H) : x i ≠ 0 := by
    intro e
    have h := (norm_nonneg _).trans_lt (b _ hi)
    simp [e] at h
  have n (i : A) (hi : i ∈ orbit H) (j : A) (hj : j ∈ orbit H)
      (ne : i ≠ j) (op : i ≠ -j) :=
    pairNorm hp (hs _ hi) (hs _ hj) (hs _ (orbit_pair hi hj ne op).1)
      (hs _ (orbit_pair hi hj ne op).2) (b _ hi) (b _ hj) (pair i hi j hj ne op)
  refine spectrum hl nonempty (fun i => depth (x i)) _ (fun i hi => congrArg depth (sy i hi))
    ?_ (fun i hi => deep (hs _ hi) (nz _ hi))
    (fun i hi => below hd nd (hs _ hi) (nz _ hi) (b _ hi)) ?_ ?_
  · intro i hi j hj e
    by_contra! t
    apply (n _ hi _ hj t.1 t.2).1
    rw [byDepth (hs _ hi) (nz _ hi), byDepth (hs _ hj) (nz _ hj),e]
  · intro i hi j hj lt
    have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
    have op : i ≠ -j := by
      intro o
      rw [o,sy _ hj] at lt
      exact lt_irrefl _ lt
    obtain ⟨a,b'⟩ := orbit_pair hi hj ne op
    obtain ⟨e,f⟩ := pair_apart hl hi hj
    exact pairDepth (hs _ hi) (hs _ hj) (hs _ a) (hs _ b') (nz _ hi) (nz _ hj) (nz _ a)
      (nz _ b') (n _ a _ b' e f).1 (n _ hi _ hj ne op).2 lt
  · intro i hi le
    have hi' := orbit_double hl hi
    exact dupDepth hp hd nd (hs _ hi) (hs _ hi') (nz _ hi) (nz _ hi') (dup _ hi) le


/-- It suffices to bound both chords through a point of maximal abscissa. -/
lemma integralScale (hp : 5 ≤ p) {a b t y z w m n : Padic p}
    (ht : t ≠ 0) (hz : ‖z‖ ≤ ‖t‖) (hm : ‖m‖ ≤ ‖t‖) (hn : ‖n‖ ≤ ‖t‖)
    (e : y^2 = cubic a b t)
    (tan : (3*t^2+a)^2 = 4 * cubic a b t * (z+2*t))
    (ch : (y-w)^2 = (t-z)^2 * (m+t+z)) (ch' : (y+w)^2 = (t-z)^2 * (n+t+z)) :
    ‖a/t^2‖ ≤ 1 ∧ ‖b/t^3‖ ≤ 1 := by
  have T : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have bound (v : Padic p) (h : ‖v‖ ≤ ‖t‖) : ‖(t-z)^2 * (v+t+z)‖ ≤ ‖t‖^3 := by
    rw [norm_mul,norm_pow,pow_succ ‖t‖]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (subBound le_rfl hz) _)
      (addBound (addBound h le_rfl) hz) (norm_nonneg _) (sq_nonneg _)
  have hy : ‖y^2‖ ≤ ‖t‖^3 := by
    have f := Padic.nonarchimedean (y-w) (y+w)
    rw [show y-w+(y+w) = 2*y by ring, norm_mul,two hp,one_mul] at f
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) f 2).trans ?_
    rcases max_choice ‖y-w‖ ‖y+w‖ with r|r
    · rw [r,← norm_pow,ch]; exact bound _ hm
    · rw [r,← norm_pow,ch']; exact bound _ hn
  rw [e] at hy
  have g : ‖3*t^2+a‖ ≤ ‖t‖^2 := by
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [← norm_pow,tan,norm_mul,norm_mul,four hp,one_mul,
      show (‖t‖^2)^2 = ‖t‖^3*‖t‖ by ring]
    exact mul_le_mul hy (addBound hz (by rw [norm_mul,two hp,one_mul])) (norm_nonneg _) (by positivity)
  have ha : ‖a‖ ≤ ‖t‖^2 := by
    have u : ‖3*t^2‖ ≤ ‖t‖^2 := by rw [norm_mul,three hp,one_mul,norm_pow]
    simpa using subBound g u
  have hb : ‖b‖ ≤ ‖t‖^3 := by
    have av : ‖a*t‖ ≤ ‖t‖^3 := by
      rw [norm_mul,pow_succ]
      exact mul_le_mul_of_nonneg_right ha T.le
    have th : ‖t^3‖ ≤ ‖t‖^3 := (norm_pow _ _).le
    simpa [cubic] using subBound hy (addBound th av)
  rw [norm_div,norm_pow,div_le_one (by positivity),norm_div,norm_pow,div_le_one (by positivity)]
  exact ⟨ha,hb⟩

lemma wholeResidue {x : PadicInt p} (e : PadicInt.toZMod x = 0) :
    ‖PadicInt.Coe.ringHom x‖ < 1 := by
  refine lt_of_le_of_ne x.property ?_
  intro h
  have hx : IsUnit x := PadicInt.isUnit_iff.mpr h
  exact (hx.map PadicInt.toZMod).ne_zero e

lemma modNonzero (hp : 5 ≤ p) :
    (2 : ZMod p) ≠ 0 ∧ (3 : ZMod p) ≠ 0 := by
  constructor
  · exact_mod_cast (show ((2 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; have := Nat.le_of_dvd (by decide) h; omega)
  · exact_mod_cast (show ((3 : ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; have := Nat.le_of_dvd (by decide) h; omega)


/-- A collision produces a multiple root. A non-root would translate
the singular class through the whole prime-order group. -/
lemma reduction (hp : 5 ≤ p) {A : Type} [AddCommGroup A] {H : AddSubgroup A} [Finite H]
    (hl : FiveOrbit.Long H) (hr : (Nat.card H).Prime) (bound : 2*p+1 < Nat.card H)
    (a b : ZMod p) (f : A → ZMod p)
    (sym : ∀ i ∈ orbit H, f (-i) = f i) (top : ∃ i ∈ orbit H, f i = 1)
    (dub : ∀ i ∈ orbit H, (3*f i^2+a)^2 = 4*cubic a b (f i)*(f (2 • i)+2*f i))
    (pairs : ∀ i ∈ orbit H, ∀ j ∈ orbit H, i ≠ j → i ≠ -j →
      2*(cubic a b (f i)+cubic a b (f j)) =
        (f i-f j)^2*((f (i+j)+f i+f j)+(f (i-j)+f i+f j)) ∧
      ((f i-f j)^2*(f (i+j)+f i+f j)-cubic a b (f i)-cubic a b (f j))^2 =
        4*cubic a b (f i)*cubic a b (f j)) :
    a = -3 ∧ b = 2 ∧ ∀ i ∈ orbit H, f i = 1 := by
  have coll : ∃ i ∈ orbit H, ∃ j ∈ orbit H, f i = f j ∧ i ≠ j ∧ i ≠ -j := by
    by_contra! h
    have c := count hl f sym (by
      intro i hi j hj e
      exact or_iff_not_imp_left.mpr (h i hi j hj e))
    have l := Finset.card_le_univ ((orbit H).image f)
    rw [ZMod.card] at l
    omega
  obtain ⟨i,hi,j,hj,e,d,t⟩ := coll
  have root : cubic a b (f i) = 0 := by
    have m := (pairs i hi j hj d t).1
    rw [← e,sub_self,zero_pow (by decide : 2 ≠ 0),zero_mul,← two_mul] at m
    have hn := (modNonzero hp).1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp m).resolve_left hn)).resolve_left hn
  have der : 3*f i^2 + a = 0 := by
    have m := dub i hi
    rw [root,mul_zero,zero_mul] at m
    exact sq_eq_zero_iff.mp m
  have factor (z : ZMod p) : cubic a b z = (z-f i)^2*(z+2*f i) := by
    unfold cubic at root ⊢
    linear_combination root + (z-f i) * der
  have every : ∀ x ∈ orbit H, f x = f i := by
    refine propagate hr f sym hi rfl ?_
    intro x hx y hy he h
    have m := (pairs x hx y hy (fun u => h (u ▸ he))
      (fun u => h ((sym _ hy).symm.trans (u ▸ he)))).2
    rw [he,root,mul_zero,zero_mul,sq_eq_zero_iff,factor] at m
    have q : (f i-f y)^2 * (f (x+y)-f i) = 0 := by linear_combination m
    exact sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left
      (pow_ne_zero 2 (sub_ne_zero.mpr h.symm)))
  obtain ⟨v,hv,hv'⟩ := top
  have one := (every v hv).symm.trans hv'
  rw [one] at der root
  unfold cubic at root
  exact ⟨by linear_combination der,by linear_combination root - der,
    fun x hx => (every x hx).trans one⟩


lemma scaleTan {a b x z t : Padic p} (ht : t ≠ 0)
    (h : (3*x^2+a)^2 = 4*cubic a b x*(z+2*x)) :
    (3*(x/t)^2+a/t^2)^2 = 4*cubic (a/t^2) (b/t^3) (x/t)*(z/t+2*(x/t)) := by
  unfold cubic at h ⊢
  field_simp
  linear_combination h

lemma scaleSum {a b x y m n t : Padic p} (ht : t ≠ 0)
    (h : 2*(cubic a b x+cubic a b y) = (x-y)^2*((m+x+y)+(n+x+y))) :
    2*(cubic (a/t^2) (b/t^3) (x/t)+cubic (a/t^2) (b/t^3) (y/t)) =
    (x/t-y/t)^2*((m/t+x/t+y/t)+(n/t+x/t+y/t)) := by
  unfold cubic at h ⊢
  field_simp
  linear_combination h

lemma scaleCross {a b x y m t : Padic p} (ht : t ≠ 0)
    (h : ((x-y)^2*(m+x+y)-cubic a b x-cubic a b y)^2 = 4*cubic a b x*cubic a b y) :
    ((x/t-y/t)^2*(m/t+x/t+y/t)-cubic (a/t^2) (b/t^3) (x/t)-
        cubic (a/t^2) (b/t^3) (y/t))^2 =
      4*cubic (a/t^2) (b/t^3) (x/t)*cubic (a/t^2) (b/t^3) (y/t) := by
  unfold cubic at h ⊢
  field_simp
  linear_combination h

lemma scaleInvariant {a b j t : Padic p} (ht : t ≠ 0)
    (h : j * (-16*(4*a^3+27*b^2)) = (-48*a)^3) :
    j * (-16*(4*(a/t^2)^3+27*(b/t^3)^2)) = (-48*(a/t^2))^3 := by
  field_simp
  linear_combination h

lemma embed_inj : Function.Injective (PadicInt.Coe.ringHom : PadicInt p →+* Padic p) :=
  fun _ _ e => PadicInt.ext e

lemma embed_as_coe (u : PadicInt p) : PadicInt.Coe.ringHom u = (u : Padic p) := rfl

lemma project (hp : 5 ≤ p) {A : Type} [AddCommGroup A] {H : AddSubgroup A} [Finite H]
    (hl : FiveOrbit.Long H) (hr : (Nat.card H).Prime) (bound : 2*p+1 < Nat.card H)
    (a b : PadicInt p) (f : A → PadicInt p)
    (sym : ∀ i ∈ orbit H, f (-i) = f i) (top : ∃ i ∈ orbit H, f i = 1)
    (dub : ∀ i ∈ orbit H, (3*(f i : Padic p)^2+a)^2 =
      4*cubic (a : Padic p) b (f i)*((f (2 • i) : Padic p)+2*f i))
    (pairs : ∀ i ∈ orbit H, ∀ j ∈ orbit H, i ≠ j → i ≠ -j →
      2*(cubic (a : Padic p) b (f i)+cubic (a : Padic p) b (f j)) =
        ((f i : Padic p)-f j)^2*((f (i+j)+ (f i : Padic p)+f j)+(f (i-j)+(f i : Padic p)+f j)) ∧
      (((f i : Padic p)-f j)^2*(f (i+j)+(f i : Padic p)+f j)-
        cubic (a : Padic p) b (f i)-cubic (a : Padic p) b (f j))^2 =
        4*cubic (a : Padic p) b (f i)*cubic (a : Padic p) b (f j)) :
    ‖(a : Padic p)+3‖ < 1 ∧ ‖(b : Padic p)-2‖ < 1 ∧
      ∀ i ∈ orbit H, ‖(f i : Padic p)-1‖ < 1 := by
  let π := (PadicInt.toZMod : PadicInt p →+* ZMod p)
  have d (i : A) (hi : i ∈ orbit H) :
      (3*π (f i)^2+π a)^2 = 4*cubic (π a) (π b) (π (f i))*(π (f (2 • i))+2*π (f i)) := by
    have e := dub i hi
    have l : (3*f i^2+a)^2 = 4*cubic a b (f i)*(f (2 • i)+2*f i) := by
      apply embed_inj
      simp only [cubic,map_pow,map_mul,map_add,map_ofNat]
      simpa only [embed_as_coe,cubic] using e
    simpa only [cubic,map_pow,map_mul,map_add,map_ofNat] using congrArg π l
  have u (i : A) (hi : i ∈ orbit H) (j : A) (hj : j ∈ orbit H) (e : i ≠ j) (q : i ≠ -j) :
      2*(cubic a b (f i)+cubic a b (f j)) =
        (f i-f j)^2*((f (i+j)+f i+f j)+(f (i-j)+f i+f j)) ∧
      ((f i-f j)^2*(f (i+j)+f i+f j)-cubic a b (f i)-cubic a b (f j))^2 =
        4*cubic a b (f i)*cubic a b (f j) := by
    obtain ⟨h,k⟩ := pairs i hi j hj e q
    constructor
    · apply embed_inj
      simp only [cubic,map_pow,map_mul,map_add,map_sub,map_ofNat]
      simpa only [embed_as_coe,cubic] using h
    · apply embed_inj
      simp only [cubic,map_pow,map_mul,map_add,map_sub,map_ofNat]
      simpa only [embed_as_coe,cubic] using k
  obtain ⟨v,hv,eq⟩ := top
  have l := reduction hp hl hr bound (π a) (π b) (fun i => π (f i))
    (fun i hi => congrArg π (sym i hi)) ⟨v,hv,by rw [eq,map_one]⟩ d
  have main : π a = -3 ∧ π b = 2 ∧ ∀ i ∈ orbit H, π (f i) = 1 := by
    apply l
    intro i hi j hj e q
    obtain ⟨h,k⟩ := u i hi j hj e q
    simpa only [cubic,map_pow,map_mul,map_add,map_sub,map_ofNat] using
      And.intro (congrArg π h) (congrArg π k)
  obtain ⟨ha,hb,hf⟩ := main
  refine ⟨?_,?_,?_⟩
  · have e := wholeResidue (x := a+3) (by change π _ = 0; rw [map_add,map_ofNat,ha,neg_add_cancel])
    rw [map_add,map_ofNat] at e
    exact e
  · have e := wholeResidue (x := b-2) (by change π _ = 0; rw [map_sub,map_ofNat,hb,sub_self])
    rw [map_sub,map_ofNat] at e
    exact e
  · intro i hi
    have e := wholeResidue (x := f i-1) (by change π _ = 0; rw [map_sub,map_one,hf _ hi,sub_self])
    rw [map_sub,map_one] at e
    exact e

lemma center (hp : 5 ≤ p) {a b : Padic p}
    (ha : ‖a+3‖ < 1) (hb : ‖b-2‖ < 1) :
    ∃ t : Padic p, t ≠ 0 ∧ ‖t‖ = 1 ∧ ‖t-1‖ < 1 ∧
      ‖a/t^2‖ = 1 ∧ ‖a/t^2+3‖ < 1 ∧ b/t^3 = -2*(a/t^2)/3 := by
  have ua : ‖a‖ = 1 := by
    simpa using unitPerturb (x := -(3:Padic p)) (by rw [norm_neg,three hp]) ha
  have na : a ≠ 0 := by intro e; simp [e] at ua
  let t := -3*b/(2*a)
  have tc : ‖t-1‖ < 1 := by
    have e : t-1 = (-3*(b-2)-2*(a+3))/(2*a) := by
      unfold t
      field_simp
      ring
    rw [e,norm_div,norm_mul,two hp,ua,one_mul,div_one]
    apply subSmall
    · rwa [norm_mul,norm_neg,three hp,one_mul]
    · rwa [norm_mul,two hp,one_mul]
  have ut : ‖t‖ = 1 := by simpa using unitPerturb (x := (1:Padic p)) norm_one tc
  have nt : t ≠ 0 := by intro e; simp [e] at ut
  refine ⟨t,nt,ut,tc,by rw [norm_div,norm_pow,ua,ut,one_pow,div_one],?_,?_⟩
  · have e : a/t^2+3 = ((a+3)+3*(t-1)*(t+1))/t^2 := by field_simp; ring
    rw [e,norm_div,norm_pow,ut,one_pow,div_one]
    apply addSmall ha
    rw [norm_mul,norm_mul,three hp,one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (addBound ut.le norm_one.le)) tc
  · have e : 2*a*t = -3*b := by unfold t; field_simp
    field_simp
    linear_combination e

lemma centeredNear {u t : Padic p} (ut : ‖t‖ = 1) (tc : ‖t-1‖ < 1)
    (hu : ‖u-1‖ < 1) : ‖u/t-1‖ < 1 := by
  have nt : t ≠ 0 := by intro e; simp [e] at ut
  rw [div_sub_one nt,norm_div,ut,div_one]
  simpa using subSmall hu tc


lemma centeredDup {a b x z : Padic p} (hb : b = -2*a/3)
    (e : (3*x^2+a)^2 = 4*cubic a b x*(z+2*x)) :
    4 * G (a+3) (x-1) * (z-1) = (x-1)^4 + (a+3)*U (a+3) (x-1) := by
  subst b
  unfold G U
  unfold cubic at e
  linear_combination -e

lemma centeredPair {a b x y m n : Padic p} (hb : b = -2*a/3)
    (e : 2*(cubic a b x+cubic a b y) = (x-y)^2*((m+x+y)+(n+x+y))) :
    ((x-1)-(y-1))^2 * ((m-1)+(n-1)) =
        2 * ((6+((x-1)+(y-1)))*((x-1)*(y-1)) + (a+3)*((2/3)+((x-1)+(y-1)))) := by
  subst b
  unfold cubic at e
  linear_combination -e

lemma centeredInvariant (hp : 5 ≤ p) {a b j : Padic p} (ha : ‖a‖ = 1) (hb : b = -2*a/3)
    (hd : ‖a+3‖ < 1)
    (e : j * (-16*(4*a^3+27*b^2)) = (-48*a)^3) :
    a+3 ≠ 0 ∧ ‖j‖ = (p:ℝ) ^ depth (a+3) := by
  subst b
  have n : a ≠ 0 := by intro z; simp [z] at ha
  have eq : j*(a+3) = 1728*a := by
    apply mul_left_cancel₀ (show (-64:Padic p)*a^2 ≠ 0 by exact mul_ne_zero (by norm_num) (pow_ne_zero 2 n))
    linear_combination e
  have ne : a+3 ≠ 0 := by
    intro g
    rw [g,mul_zero] at eq
    exact (mul_ne_zero (by norm_num) n) eq.symm
  have hn : ‖(1728:Padic p)‖ = 1 := by
    rw [show (1728:Padic p) = 2^6 * 3^3 by norm_num, norm_mul,norm_pow,norm_pow,two hp,
      three hp,one_pow,one_pow,one_mul]
  have h := congrArg (fun x : Padic p => ‖x‖) eq
  change ‖j*(a+3)‖ = ‖(1728:Padic p)*a‖ at h
  rw [norm_mul,norm_mul,hn,ha,one_mul,byDepth hd ne,scale,inv_pow,← div_eq_mul_inv] at h
  exact ⟨ne,(div_eq_one_iff_eq (by positivity)).mp h⟩

end Local

lemma obstruction {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    {A : Type} [AddCommGroup A] {H : AddSubgroup A} [Finite H]
    (hl : FiveOrbit.Long H) (nonempty : (orbit H).Nonempty) {a b j : Padic p}
    (ha : ‖a+3‖ < 1) (hb : ‖b-2‖ < 1) (f : A → Padic p)
    (hs : ∀ i ∈ orbit H, ‖f i - 1‖ < 1)
    (sym : ∀ i ∈ orbit H, f (-i) = f i)
    (inv : j * (-16*(4*a^3+27*b^2)) = (-48*a)^3)
    (dub : ∀ i ∈ orbit H, (3*f i^2+a)^2 = 4*cubic a b (f i)*(f (2 • i)+2*f i))
    (pairs : ∀ i ∈ orbit H, ∀ k ∈ orbit H, i ≠ k → i ≠ -k →
      2*(cubic a b (f i)+cubic a b (f k)) =
        (f i-f k)^2*((f (i+k)+f i+f k)+(f (i-k)+f i+f k))) :
    ∃ d : ℕ, 0 < d ∧ ‖j‖ = (p : ℝ) ^ (Nat.card H * d) := by
  obtain ⟨t,ht,ut,tc,an,bn,br⟩ := center hp ha hb
  obtain ⟨nd,eq⟩ := centeredInvariant hp an br bn (scaleInvariant ht inv)
  have r := localSpectrum hp hl nonempty _ bn nd (fun i => f i/t-1)
    (fun i hi => centeredNear ut tc (hs i hi)) (fun i hi => by rw [sym i hi])
    (fun i hi => centeredDup br (scaleTan ht (dub i hi)))
    (fun i hi k hk e q => centeredPair br (scaleSum ht (pairs i hi k hk e q)))
  obtain ⟨d,h,e⟩ := r
  exact ⟨d,h,by rw [eq,e]⟩

section Curve

variable {p : ℕ} [Fact p.Prime] {W : WeierstrassCurve (Padic p)} [W.IsShortNF]

lemma cross {i k : W.toAffine.Point} (hi : i ≠ 0) (hk : k ≠ 0) (e : X i ≠ X k) :
    ((X i-X k)^2*(X (i+k)+X i+X k)-cubic W.a₄ W.a₆ (X i)-cubic W.a₄ W.a₆ (X k))^2 =
      4*cubic W.a₄ W.a₆ (X i)*cubic W.a₄ W.a₆ (X k) := by
  rw [← chord hi hk e,← curve hi,← curve hk]
  ring

omit [W.IsShortNF] in
lemma x_neg (i : W.toAffine.Point) : X (-i) = X i := by
  cases i with
  | zero => rfl
  | some x y h => simp [Point.neg_some,X]

lemma normalized {H : AddSubgroup W.toAffine.Point} [Finite H] (hp : 5 ≤ p)
    (hl : FiveOrbit.Long H) (nonempty : (orbit H).Nonempty) :
    ∃ (t : Padic p) (a b : PadicInt p) (f : W.toAffine.Point → PadicInt p),
      t ≠ 0 ∧ (a : Padic p) = W.a₄ / t^2 ∧ (b : Padic p) = W.a₆ / t^3 ∧
      (∀ i ∈ orbit H, (f i : Padic p) = X i/t) ∧ ∃ i ∈ orbit H, f i = 1 := by
  obtain ⟨v,hv,maxi⟩ := Finset.exists_max_image (orbit H) (fun i => ‖X i‖) nonempty
  have h₂ := orbit_double hl hv
  obtain ⟨v0,vin⟩ := mem_orbit.mp hv
  have ord := hl _ vin v0
  have ⟨s,t⟩ := FiveOrbit.separate ord (i := 1) (j := 2) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  rw [one_smul] at s t
  have v₂ := (mem_orbit.mp h₂).1
  have ne := apart v0 v₂ s t
  have nv : X v ≠ 0 := by
    intro e
    have h := maxi _ h₂
    rw [e,norm_zero] at h
    exact ne (e.trans (norm_le_zero_iff.mp h).symm)
  obtain ⟨u,w⟩ := orbit_pair hv h₂ s t
  obtain ⟨a,b⟩ := integralScale hp nv (maxi _ h₂) (maxi _ u) (maxi _ w)
    (curve v0) (tangent v0 v₂) (chord v0 v₂ ne) (both v0 v₂ ne)
  have ex (i : W.toAffine.Point) : ∃ z : PadicInt p, i ∈ orbit H → (z : Padic p) = X i/X v := by
    by_cases h : i ∈ orbit H
    · have u : ‖X i/X v‖ ≤ 1 := by
        rw [norm_div,div_le_one (norm_pos_iff.mpr nv)]
        exact maxi i h
      exact ⟨⟨_,u⟩,fun _ => rfl⟩
    · exact ⟨0,fun m => (h m).elim⟩
  choose f hf using ex
  refine ⟨X v,⟨_,a⟩,⟨_,b⟩,f,nv,rfl,rfl,hf,v,hv,PadicInt.ext ?_⟩
  rw [hf _ hv,div_self nv]
  rfl


lemma short [W.IsElliptic] (hp : 5 ≤ p) (R : W.toAffine.Point)
    (pr : (addOrderOf R).Prime) (big : 2*p+1 < addOrderOf R) :
    ∃ d : ℕ, 0 < d ∧ ‖W.j‖ = (p:ℝ) ^ (addOrderOf R * d) := by
  let H := AddSubgroup.zmultiples R
  have hf : IsOfFinAddOrder R :=
    isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨_,pr.pos,addOrderOf_nsmul_eq_zero R⟩
  let : Finite H := hf.finite_zmultiples
  have l : 11 ≤ addOrderOf R := by omega
  have hl : FiveOrbit.Long H := FiveOrbit.size pr l
  have ne : R ≠ 0 := by simpa using FiveOrbit.alive l (i := 1) (by decide) (by decide)
  have hn : (orbit H).Nonempty := ⟨R,mem_orbit.mpr ⟨ne,AddSubgroup.mem_zmultiples _⟩⟩
  obtain ⟨t,a,b,f,ht,ha,hb,hf,top⟩ := normalized hp hl hn
  have sym (i : W.toAffine.Point) (hi : i ∈ orbit H) : f (-i) = f i := by
    obtain ⟨n,h⟩ := mem_orbit.mp hi
    apply PadicInt.ext
    rw [hf _ (mem_orbit.mpr ⟨neg_ne_zero.mpr n,H.neg_mem h⟩),hf _ hi,x_neg]
  have tan (i : W.toAffine.Point) (hi : i ∈ orbit H) :
      (3*(f i : Padic p)^2+a)^2 = 4*cubic (a : Padic p) b (f i)*((f (2 • i) : Padic p)+2*f i) := by
    have h := orbit_double hl hi
    rw [hf _ hi,hf _ h,ha,hb]
    exact scaleTan ht (tangent (mem_orbit.mp hi).1 (mem_orbit.mp h).1)
  have chords (i : W.toAffine.Point) (hi : i ∈ orbit H) (k : W.toAffine.Point) (hk : k ∈ orbit H)
      (e : i ≠ k) (op : i ≠ -k) :
      2*(cubic (a : Padic p) b (f i)+cubic (a : Padic p) b (f k)) =
        ((f i : Padic p)-f k)^2*((f (i+k)+ (f i : Padic p)+f k)+(f (i-k)+(f i : Padic p)+f k)) ∧
      (((f i : Padic p)-f k)^2*(f (i+k)+(f i : Padic p)+f k)-
        cubic (a : Padic p) b (f i)-cubic (a : Padic p) b (f k))^2 =
        4*cubic (a : Padic p) b (f i)*cubic (a : Padic p) b (f k) := by
    obtain ⟨u,v⟩ := orbit_pair hi hk e op
    rw [hf _ hi,hf _ hk,hf _ u,hf _ v,ha,hb]
    have ni := (mem_orbit.mp hi).1
    have nk := (mem_orbit.mp hk).1
    have nx := FiveOrbit.apart ni nk e op
    exact ⟨scaleSum ht (pairSum ni nk nx),scaleCross ht (cross ni nk nx)⟩
  have hsize : Nat.card H = addOrderOf R := Nat.card_zmultiples _
  obtain ⟨aa,bb,ff⟩ := project hp hl (by rwa [hsize]) (by rwa [hsize]) a b f sym top tan chords
  have inv : W.j * (-16 * (4*W.a₄^3 + 27*W.a₆^2)) = (-48*W.a₄)^3 := by
    rw [← Δ_of_isShortNF,← c₄_of_isShortNF,j_eq,mul_comm,mul_inv_cancel_left₀]
    rw [← W.coe_Δ']
    exact W.Δ'.ne_zero
  have inv' := scaleInvariant ht inv
  rw [← ha,← hb] at inv'
  rw [← hsize]
  exact obstruction hp hl hn aa bb (fun i => (f i : Padic p)) ff
    (fun i hi => by rw [sym _ hi]) inv' tan (fun i hi k hk e op => (chords i hi k hk e op).1)

end Curve

end
end NodalSpectrum

open WeierstrassCurve WeierstrassCurve.Affine

theorem Conjectures.CenterManuscripts.MazurPrimePoleMultiplicity : (by
  classical
  exact ∀ (p : ℕ) [Fact (Nat.Prime p)], 5 ≤ p →
    ∀ (E : WeierstrassCurve (Padic p)) [E.IsElliptic], ∀ P : E.toAffine.Point,
    (addOrderOf P).Prime → 2 * p + 1 < addOrderOf P →
    ∃ d : ℕ, 0 < d ∧ ‖E.j‖ = (p : ℝ) ^ (addOrderOf P * d)) := by
  classical
  intro p _ hp E _ P pr big
  let : Invertible (2 : Padic p) := invertibleOfNonzero (by norm_num)
  let : Invertible (3 : Padic p) := invertibleOfNonzero (by norm_num)
  obtain ⟨c,hc⟩ := E.exists_variableChange_isShortNF
  let e := (Point.equivVariableChange E c).symm
  rw [← variableChange_j E c,← e.addOrderOf_eq P]
  exact NodalSpectrum.short hp (e P) (by rwa [e.addOrderOf_eq]) (by rwa [e.addOrderOf_eq])
