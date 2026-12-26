import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitResidueDensity.Preserve

/-!
Compare with arbitrarily prescribed finite orbit residues to extend a zero to the whole orbit
at one parameter. Infinitely many such parameters give a univariate polynomial identity for
each word.
-/

namespace SDR
noncomputable section
open Filter Topology Finset
open SurfaceCore SurfaceDigitLength SurfaceGrowthGap SFB
variable {D : Data} {M : ℕ} {F : E} {u w v : Word} {L : LiftHyp D}
variable {W : ℕ → Prop} {S : Setup W} {e b : ℕ} {s t : ℤ} {p : Pt}

lemma propagate {f : Form} {a : Word} (ha : Reduced a) (B : ℕ)
    (h : ∀ q, Reduced (a++q) → Tall B q → run S b e (a++q) t f = 0) (v : Word) :
    run S b e v t f = 0 := by
  let M := (run S b e v t f).natAbs + 1
  let F := env S.D (S.T b e t)
  have : NeZero M := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨q,_,hr,ht,_,_,_,he⟩ := correct (M:=M) F a (a.reverse++v) [] ha B
  have hm : modPt M (F.v (a++q)) = modPt M (F.v v) := by
    rw [F.mod_app,he,← F.mod_app,F.app,F.app]
    exact congrArg (modPt M) (act_act_reverse F.K F.a F.b F.c a (F.v v))
  have h1 : (run S b e (a++q) t f:ZMod M) = (run S b e v t f:ZMod M) :=
    form_mod f t _ _ _ hm
  rw [h q hr ht,Int.cast_zero] at h1
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ((ZMod.intCast_zmod_eq_zero_iff_dvd _ M).mp h1.symm)
  rw [Int.natAbs_natCast];exact Nat.lt_succ_self _

lemma threshold (S : Setup W) (b e : ℕ) (f : Form) :
    ∃ j B N : ℕ, ∀ (w : Word) (t : ℕ), N ≤ t → Reduced w → Tall B (w.drop j) →
      run S b e w t f = 0 → ∀ v, run S b e v t f = 0 := by
  obtain ⟨m,hm⟩ := preserve S b e f
  refine ⟨2*m+1,thick S.J m,S.start b e [] + m + 1,?_⟩
  intro w t ht hr hh hz v
  obtain ⟨i,s,u,rfl,hs,hu⟩ := tall_cut hh
  obtain ⟨j,l,hij,hil,hjl⟩ : ∃ j l : I, i ≠ j ∧ i ≠ l ∧ j ≠ l := by
    exact (by decide : ∀ i : I, ∃ j l : I, i ≠ j ∧ i ≠ l ∧ j ≠ l) i
  have ha : Reduced (i::s) := (reduced_iff_chain _).mpr
    (((reduced_iff_chain ((i::s)++u)).mp hr).left_of_append)
  refine propagate (a:=i::s) ha (thick S.J m) ?_ v
  intro q hq htq
  exact hm hij hil hjl (by omega : (m:ℤ) < t) (S.fit (L:=[]) (by omega)) hs.ge hu htq hr hq hz

lemma vanishing {x : QuadPt} (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) (hb : 2 ≤ b)
    (hm : 0 < M) (hx : Good S b e x) (f : Form)
    (hf : ∀ (w : Word) (t : ℕ) (p : Pt), link S.X (S.T b e t) e w p →
      Class S b e M x (extend t p) → run S b e w t f = 0) (v : Word) (s : ℤ) :
    run S b e v s f = 0 := by
  obtain ⟨u,hu,he,hp⟩ := good_word hb hx
  obtain ⟨j,B,N,ht⟩ := threshold S b e f
  obtain ⟨P,hP⟩ := form_poly S b e v f
  have h0 : P = 0 := by
    apply P.eq_zero_of_infinite_isRoot
    apply Set.infinite_of_not_bddAbove
    rintro ⟨a,ha⟩
    obtain ⟨n,R,hR,hr⟩ := (lots L hB hb hm hu he hp j B (N + a.toNat + 1)).exists
    obtain ⟨w,hw⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hR)
    obtain ⟨h1,h2,t,p,h3,_,h4,h5,h6,h7⟩ := hr w hw
    have h8 := hf w t p h4 (in_class h4 h5 h6 h7)
    have h9 := ht w t (by omega) h1 h2 h8 v
    rw [hP] at h9
    have h10 : (t:ℤ) ≤ a := ha (show P.IsRoot (t:ℤ) from h9)
    omega
  rw [hP,h0,Polynomial.eval_zero]

lemma dense {x : QuadPt} (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) (hb : 2 ≤ b)
    (hm : 0 < M) (hx : Good S b e x) (g : MvPolynomial (Fin 4) ℚ)
    (hg : ∀ y, Class S b e M x y → readQ g y = 0)
    (y : QuadPt) (hy : S.solves b e (y 0) (xyz y)) : readQ g y = 0 := by
  obtain ⟨f,d,hd⟩ := clear_form S b e g
  obtain ⟨v,_,hv⟩ := sol_word S.good S.X (S.size b e (y 0)) e (xyz y 0) (xyz y 1) (xyz y 2) hy
  have h1 : link S.X (S.T b e (y 0)) e v (xyz y) := hv
  have h2 : ∀ (w : Word) (t : ℕ) (p : Pt), link S.X (S.T b e t) e w p →
      Class S b e M x (extend t p) → run S b e w t f = 0 := by
    intro w t p hl hc
    have h3 := (hd w t p hl).2
    rw [hg _ hc,mul_zero] at h3
    exact_mod_cast h3
  obtain ⟨hne,he⟩ := hd v _ _ h1
  rw [ext_xyz,vanishing L hB hb hm hx f h2,Int.cast_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast hne)

lemma residues (L : LiftHyp S.D) (hB : SIO.Budget S.D S.X) (hb : 2 ≤ b)
    (hm : 0 < M) (he : W e) (a : ℤ) :
    ∃ x, Good S b e x ∧ (M:ℤ) ∣ x 0-a := by
  obtain ⟨u,hu,_,he'⟩ := S.good.long_words e he 0
  obtain ⟨f,hf⟩ := S.exact_at (e:=e) (w:=u) he'
  obtain ⟨n,R,hR,hr⟩ := (lots L hB hb hm hu (e:=e) (s:=a) he' (hf _) 0 0 0).exists
  obtain ⟨w,hw⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hR)
  obtain ⟨_,_,t,p,_,_,h1,h2,h3,_⟩ := hr w hw
  refine ⟨extend t p,⟨?_,congrArg (Nat.cast : ℕ → ℤ) h2.symm⟩,h3⟩
  rw [xyz_ext];exact h1.ev

end
end SDR
