import Mathlib
import Conjectures.Bsd.ClosureVmarkWallpencilBridge.Domains

/- Adapted from openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
   BSD/RADCOM/Pencil/Proof/{Reach,Hit,Propagation}, Apache-2.0. -/
noncomputable section
open Conjectures.Bsd
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.SeedC03 (Sheet)
open Conjectures.Bsd.TowerUnified

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat Conjectures.Bsd.SeedC03.Sheet

section
variable {S : Finset ℕ} {P : HMat ℕ → Prop}

theorem axis_descent {a : HMat ℕ} (ha : a.On S)
    (high : ∀ v, a ≤ v → P v)
    (step : ∀ i ∈ S, ∃ q : ℚ, 0 < q ∧ ∀ v, P (v + q • diagId {i}) → P v)
    (u : HMat ℕ) (hu : u.On S) : P u := by
  obtain ⟨r, -, hr⟩ := bound_diag (ha.sub hu)
  suffices aux : ∀ I ⊆ S, ∃ d : HMat ℕ, r • diagId I ≤ d ∧ ∀ v, P (v+d) → P v by
    obtain ⟨d, hd, h⟩ := aux S (Finset.Subset.refl _)
    exact h u (high _ (sub_le_iff_le_add'.mp (hr.trans hd)))
  intro I hIS
  induction I using Finset.induction_on with
  | empty =>
    exact ⟨0, by simp, by simp⟩
  | @insert i I hi ih =>
    obtain ⟨hiS, hIS⟩ := Finset.insert_subset_iff.mp hIS
    obtain ⟨d, hd, h⟩ := ih hIS
    obtain ⟨q, hq, hq'⟩ := step i hiS
    obtain ⟨n : ℕ, hn⟩ := exists_nat_gt (r/q)
    refine ⟨d + n • (q • diagId {i}), ?_, ?_⟩
    · rw [← Finset.union_singleton, diagId_union (Finset.disjoint_singleton_right.mpr hi),
        smul_add, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      exact add_le_add hd (smul_le_smul_of_nonneg_right ((div_lt_iff₀ hq).mp hn).le (diagId_nonneg _))
    · intro v
      clear hn
      induction n with
      | zero => simpa using h v
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc d, ← add_assoc v]
        exact fun he => ih (hq' _ he)

end

variable {T : Tower} {u d : HMat ℕ} {s t : T.A}

theorem high_lift [T.Laws] (p : T.Pencil d s t) (hs : d.Step) {v : HMat ℕ}
    (hv : u+d+d+d ≤ v) {f : T.A} (hf : f ∈ T.H (v-u)) :
    ∃ a ∈ T.H (v-(u+d)), ∃ b ∈ T.H (v-(u+d)), f = a*s+b*t := by
  have h : (3 : ℝ) • d ≤ v-u := by
    rw [le_sub_iff_add_le', show (3 : ℝ) = 1+1+1 by norm_num, add_smul, add_smul, one_smul,
      ← add_assoc, ← add_assoc]
    exact hv
  obtain ⟨a,ha,b,hb,rfl⟩ := T.pencil_lift p hs hf ⟨3,by norm_num,h⟩
  rw [← sub_sub]
  exact ⟨a,ha,b,hb,by rw [mul_comm a, mul_comm b]⟩

end Conjectures.Bsd.TowerUnified.Pen.Proof

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat Conjectures.Bsd.SeedC03.Sheet

section
variable {R : Type*} [CommMonoid R] {M : Type*} [AddCommGroup M]
  [DistribMulAction R M] {p q s t z : R} {x y : M}

def Hit (s t : R) (x : M) : Prop := ∃ a b, x = s • a + t • b

def HitZ (z s t : R) (x : M) : Prop := ∃ n : ℕ, Hit s t (z ^ n • x)

theorem Hit.right (s t : R) (x : M) : Hit s t (t • x) := ⟨0, x, by simp⟩

theorem Hit.add (hx : Hit s t x) (hy : Hit s t y) : Hit s t (x+y) := by
  obtain ⟨a,b,rfl⟩ := hx
  obtain ⟨c,d,rfl⟩ := hy
  exact ⟨a+c,b+d,by rw [smul_add, smul_add, add_add_add_comm]⟩

theorem Hit.smul (h : Hit s t x) (z : R) : Hit s t (z • x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨z • a, z • b, by rw [smul_add, smul_comm z s, smul_comm z t]⟩

theorem Hit.extend (h : Hit s t x) (p : R) : Hit (p*s) t (p • x) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a,p • b,by rw [smul_add, mul_smul, smul_comm p t]⟩

theorem Hit.sat (h : Hit s t x) (z : R) : HitZ z s t x := ⟨0,by simpa⟩

theorem HitZ.of_pow {n : ℕ} (h : HitZ z s t (z ^ n • x)) : HitZ z s t x := by
  obtain ⟨m,hm⟩ := h
  exact ⟨m+n, by rwa [pow_add, mul_smul]⟩

theorem HitZ.one (h : HitZ 1 s t x) : Hit s t x := by
  obtain ⟨n,hn⟩ := h
  simpa using hn

theorem HitZ.smul (h : HitZ z s t x) (p : R) : HitZ z s t (p • x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [smul_comm]; exact hn.smul p⟩

theorem HitZ.both (hx : HitZ z s t x) (hy : HitZ z s t y) :
    ∃ n : ℕ, Hit s t (z ^ n • x) ∧ Hit s t (z ^ n • y) := by
  obtain ⟨m,hm⟩ := hx
  obtain ⟨n,hn⟩ := hy
  refine ⟨m+n,?_,?_⟩
  · rw [add_comm, pow_add, mul_smul]
    exact hm.smul _
  · rw [pow_add, mul_smul]
    exact hn.smul _

theorem HitZ.add (hx : HitZ z s t x) (hy : HitZ z s t y) : HitZ z s t (x+y) := by
  obtain ⟨n,hn,hn'⟩ := hx.both hy
  exact ⟨n,by rw [smul_add]; exact hn.add hn'⟩

theorem HitZ.extend (h : HitZ z s t x) (p : R) : HitZ z (p*s) t (p • x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [smul_comm]; exact hn.extend p⟩

theorem HitZ.split_mul (h : HitZ (z*p) s t x) : ∃ n : ℕ, HitZ z s t (p ^ n • x) := by
  obtain ⟨n,hn⟩ := h
  rw [mul_pow, mul_smul] at hn
  exact ⟨n,n,hn⟩

structure RegPair (M : Type*) [AddCommGroup M] [DistribMulAction R M] (s t : R) : Prop where
  cancel {x y : M} : s • x = s • y → t • x = t • y → x = y
  solve {x y : M} : t • x = s • y → ∃ e, x = s • e ∧ y = t • e

theorem RegPair.reduce (h : RegPair M s t) (hx : Hit (s*p) t (s • x)) : Hit p t x := by
  obtain ⟨a,b,he⟩ := hx
  have rel : t • b = s • (x - p • a) := by
    rw [smul_sub, he, mul_smul]; abel
  obtain ⟨e,-,he⟩ := h.solve rel
  exact ⟨a,e,sub_eq_iff_eq_add'.mp he⟩

theorem RegPair.reduce_pow (h : RegPair M s t) (n : ℕ)
    (hx : Hit (s ^ (n+1)) t (s ^ n • x)) : Hit s t x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    apply ih
    apply h.reduce
    rwa [← pow_succ', ← mul_smul, ← pow_succ']

theorem RegPair.reduce_sat (h : RegPair M s t) (n : ℕ)
    (hx : HitZ z (s ^ (n+1)) t (s ^ n • x)) : HitZ z s t x := by
  obtain ⟨m,hm⟩ := hx
  exact ⟨m,h.reduce_pow n (by rwa [smul_comm])⟩

variable {a b c d e : M}

structure Problem (s t p q : R) (x a b c d : M) : Prop where
  fst : s • x = p • a + q • b
  snd : t • x = p • c + q • d

structure Obstructs (s t p q : R) (a b c d e : M) : Prop where
  fst : s • d - t • b = p • e
  snd : t • a - s • c = q • e

theorem Problem.smul (h : Problem s t p q x a b c d) (r : R) :
    Problem s t p q (r • x) (r • a) (r • b) (r • c) (r • d) where
  fst := by rw [smul_comm, h.fst, smul_add, smul_comm r p, smul_comm r q]
  snd := by rw [smul_comm, h.snd, smul_add, smul_comm r p, smul_comm r q]

theorem Obstructs.smul (h : Obstructs s t p q a b c d e) (r : R) :
    Obstructs s t p q (r • a) (r • b) (r • c) (r • d) (r • e) where
  fst := by rw [smul_comm s, smul_comm t, ← smul_sub, h.fst, smul_comm]
  snd := by rw [smul_comm t, smul_comm s, ← smul_sub, h.snd, smul_comm]

theorem Problem.obstruction (horiz : RegPair M p q)
    (h : Problem s t p q x a b c d) : ∃ e, Obstructs s t p q a b c d e := by
  have he : t • (s • x) = s • (t • x) := smul_comm ..
  rw [h.fst, h.snd, smul_add, smul_add] at he
  have eq : q • (s • d - t • b) = p • (t • a - s • c) := by
    rw [smul_sub, smul_sub, smul_comm q s, smul_comm q t, smul_comm p t, smul_comm p s,
      sub_eq_sub_iff_add_eq_add, add_comm]
    exact he.symm
  obtain ⟨e,h₁,h₂⟩ := horiz.solve eq
  exact ⟨e,h₁,h₂⟩

theorem Problem.solve_clean (vert : RegPair M s t)
    (h : Problem s t p q x a b c d)
    (hac : t • a = s • c) (hbd : t • b = s • d) :
    Hit p q x := by
  obtain ⟨g,rfl,rfl⟩ := vert.solve hac
  obtain ⟨k,rfl,rfl⟩ := vert.solve hbd
  refine ⟨g,k,vert.cancel ?_ ?_⟩
  · rw [h.fst, smul_add, smul_comm s p, smul_comm s q]
  · rw [h.snd, smul_add, smul_comm t p, smul_comm t q]

theorem Problem.solve (vert : RegPair M s t)
    (h : Problem s t p q x a b c d) (ho : Obstructs s t p q a b c d e)
    (hit : Hit s t e) : Hit p q x := by
  obtain ⟨k,g,rfl⟩ := hit
  have h' : Problem s t p q x (a - q • g) (b + p • g) (c + q • k) (d - p • k) :=
    ⟨by rw [h.fst, smul_sub, smul_add, smul_comm]; abel,
     by rw [h.snd, smul_sub, smul_add, smul_comm]; abel⟩
  apply h'.solve_clean vert
  · rw [smul_sub, smul_add, sub_eq_iff_eq_add.mp ho.snd,
      smul_add, smul_comm q s, smul_comm q t]
    abel
  · rw [smul_add, smul_sub, sub_eq_iff_eq_add.mp ho.fst,
      smul_add, smul_comm p s, smul_comm p t]
    abel

theorem Problem.solve_sat (vert : RegPair M s t)
    (h : Problem s t p q x a b c d) (ho : Obstructs s t p q a b c d e)
    (hit : HitZ z s t e) : HitZ z p q x := by
  obtain ⟨n,hn⟩ := hit
  exact ⟨n,(h.smul _).solve vert (ho.smul _) hn⟩

theorem cancel_pow (P : M → Prop)
    (closed : ∀ y, P y → P (s • y) ∧ P (t • y))
    (step : ∀ y, P y → HitZ z p q (s • y) → HitZ z p q (t • y) → HitZ z p q y)
    (m n : ℕ) (hx : P x)
    (hs : HitZ z p q (s ^ m • x)) (ht : HitZ z p q (t ^ n • x)) :
    HitZ z p q x := by
  induction m generalizing n x with
  | zero => simpa using hs
  | succ m ih =>
    induction n generalizing x with
    | zero => simpa using ht
    | succ n jh =>
      refine step x hx (ih (n+1) (closed _ hx).1 ?_ ?_) (jh (closed _ hx).2 ?_ ?_)
      · rwa [← mul_smul, ← pow_succ]
      · rw [smul_comm]; exact ht.smul s
      · rw [smul_comm]; exact hs.smul t
      · rwa [← mul_smul, ← pow_succ]

end

structure Op (T : Tower) (S : Finset ℕ) where
  deg : HMat ℕ
  val : T.A
  width : deg.Width S
  mem : val ∈ T.H deg

variable {T : Tower} {S : Finset ℕ}

theorem Op.ext {x y : Op T S} (hd : x.deg = y.deg) (hv : x.val = y.val) : x = y := by
  cases x
  cases y
  cases hd
  cases hv
  rfl

namespace Op
variable [T.Laws]

instance : Mul (Op T S) :=
  ⟨fun p q => ⟨_,_,p.width.add q.width,T.mul_mem p.mem q.mem⟩⟩

instance : One (Op T S) := ⟨⟨0,1,.zero,T.one_mem⟩⟩

theorem deg_one : (1 : Op T S).deg = 0 := rfl

theorem val_one : (1 : Op T S).val = 1 := rfl

theorem deg_mul (p q : Op T S) : (p*q).deg = p.deg + q.deg := rfl

theorem val_mul (p q : Op T S) : (p*q).val = p.val * q.val := rfl

instance : CommMonoid (Op T S) where
  mul_assoc _ _ _ := Op.ext (add_assoc ..) (mul_assoc ..)
  one_mul _ := Op.ext (zero_add _) (one_mul _)
  mul_one _ := Op.ext (add_zero _) (mul_one _)
  mul_comm _ _ := Op.ext (add_comm ..) (mul_comm ..)

theorem deg_pow (p : Op T S) (n : ℕ) : (p^n).deg = n • p.deg := by
  induction n with
  | zero => simp [deg_one]
  | succ n ih => rw [pow_succ, deg_mul, ih, succ_nsmul]

end Op

structure Pair (d : HMat ℕ) (s t : Op T S) : Prop where
  fst : s.deg = d
  snd : t.deg = d
  step : d.Step
  pencil : T.Pencil d s.val t.val

variable {a d u v : HMat ℕ} {s t p q z : Op T S}

theorem Pair.width (h : Pair d s t) : d.Width S := h.fst ▸ s.width

theorem pair {f g : T.A} (hon : d.On S) (hs : d.Step) (p : T.Pencil d f g) :
    Pair d (⟨d,f,hs.width hon,p.left⟩ : Op T S) ⟨d,g,hs.width hon,p.right⟩ :=
  ⟨rfl,rfl,hs,p⟩

variable [T.Laws]

theorem exists_pair (T : Tower) [T.Laws] (hon : d.On S) (hs : d.Step) :
    ∃ s t : Op T S, Pair d s t := by
  obtain ⟨f,g,p⟩ := T.exists_pencil hs
  exact ⟨_,_,pair hon hs p⟩

structure Grading (T : Tower) [T.Laws] (S : Finset ℕ)
    (M : Type*) [AddCommGroup M] [DistribMulAction (Op T S) M] where
  pr : HMat ℕ → M →+ M
  idem (u : HMat ℕ) (x) : pr u (pr u x) = pr u x
  shift (u : HMat ℕ) (s : Op T S) (x) : pr (u+s.deg) (s • x) = s • pr u x
  reg {d : HMat ℕ} {s t : Op T S} : Pair d s t → RegPair M s t
  add {p q r : Op T S} : p.deg = r.deg → q.deg = r.deg → r.val = p.val + q.val →
    ∀ x : M, r • x = p • x + q • x

variable {M : Type*} [AddCommGroup M] [DistribMulAction (Op T S) M]

namespace Grading

variable (G : Grading T S M)

def Here (u : HMat ℕ) (x : M) : Prop := G.pr u x = x

include G in

theorem high (P : Pair d s t) (hz : d+d+d ≤ z.deg) (x : M) :
    Hit s t (z • x) := by
  have hv : 0+d+d+d ≤ z.deg := by simpa using hz
  have m : z.val ∈ T.H (z.deg-0) := by simpa using z.mem
  obtain ⟨f,hf,g,hg,e⟩ := high_lift P.pencil P.step hv m
  rw [zero_add] at hf hg
  let a : Op T S := ⟨_,_,z.width.sub P.width,hf⟩
  let b : Op T S := ⟨_,_,z.width.sub P.width,hg⟩
  have a' : (a*s).deg = z.deg := by rw [Op.deg_mul, P.fst]; exact sub_add_cancel ..
  have b' : (b*t).deg = z.deg := by rw [Op.deg_mul, P.snd]; exact sub_add_cancel ..
  rw [G.add a' b' e, mul_comm a, mul_comm b, mul_smul, mul_smul]
  exact ⟨_,_,rfl⟩

theorem shift' (u : HMat ℕ) (es : s.deg = d) (x : M) :
    G.pr (u+d) (s • x) = s • G.pr u x := es ▸ G.shift u s x

variable {G} {x y : M}

theorem Here.congr (h : G.Here u x) (e : u = v) : G.Here v x := e ▸ h

theorem Here.sub (hx : G.Here u x) (hy : G.Here u y) : G.Here u (x-y) := by
  unfold Here; rw [map_sub, hx, hy]

theorem Here.smul (h : G.Here u x) (s : Op T S) : G.Here (u+s.deg) (s • x) := by
  unfold Here; rw [G.shift, h]

theorem Here.smul' (h : G.Here u x) (es : s.deg = d) : G.Here (u+d) (s • x) :=
  es ▸ h.smul s

theorem Here.split (h : G.Here (u+d) x) (P : Pair d s t) (hit : Hit s t x) :
    ∃ a b, G.Here u a ∧ G.Here u b ∧ x = s • a + t • b := by
  obtain ⟨a,b,rfl⟩ := hit
  unfold Here at h
  rw [map_add, G.shift' u P.fst, G.shift' u P.snd] at h
  exact ⟨_,_,G.idem u a,G.idem u b,h.symm⟩

theorem here_of_pair (P : Pair d s t)
    (hs : G.Here (u+d) (s • x)) (ht : G.Here (u+d) (t • x)) : G.Here u x := by
  unfold Here at *
  rw [G.shift' u P.fst] at hs
  rw [G.shift' u P.snd] at ht
  exact (G.reg P).cancel hs ht

theorem chase (V : Pair a s t) (H : Pair d p q)
    (good : ∀ e, G.Here (u+a+a) e → HitZ z s t e)
    (hx : G.Here (u+d+d) x)
    (hs : Hit p q (s • x)) (ht : Hit p q (t • x)) :
    HitZ z p q x := by
  have e₁ : u+d+d+a = u+a+d+d := by abel
  obtain ⟨A,B,hA,hB,e⟩ := ((hx.smul' V.fst).congr e₁).split H hs
  obtain ⟨C,D,hC,hD,e'⟩ := ((hx.smul' V.snd).congr e₁).split H ht
  have prob : Problem s t p q x A B C D := ⟨e,e'⟩
  obtain ⟨r,ho⟩ := prob.obstruction (G.reg H)
  refine prob.solve_sat (G.reg V) ho (good r (here_of_pair H ?_ ?_))
  · rw [← ho.fst, add_right_comm (u+a)]
    exact (hD.smul' V.fst).sub (hB.smul' V.snd)
  · rw [← ho.snd, add_right_comm (u+a)]
    exact (hA.smul' V.snd).sub (hC.smul' V.fst)

end Grading

end Conjectures.Bsd.TowerUnified.Pen.Proof

namespace Conjectures.Bsd.TowerUnified.Pen.Proof

open HMat Conjectures.Bsd.SeedC03.Sheet

variable {T : Tower} [T.Laws] {S : Finset ℕ}
  {M : Type*} [AddCommGroup M] [DistribMulAction (Op T S) M]
  {B D : Set (HMat ℕ)} {u a d : HMat ℕ}
  {x : M} {s t p q z : Op T S}

namespace Grading
variable (G : Grading T S M)

def Good (z : Op T S) (a : HMat ℕ) (s t : Op T S) (u : HMat ℕ) : Prop :=
  ∀ x, G.Here (u+a+a) x → HitZ z s t x

def ExactUpTo (D : Set (HMat ℕ)) (z : Op T S) : Prop :=
  ∀ ⦃d : HMat ℕ⦄ ⦃p q : Op T S⦄, Pair d p q → ∀ u ∈ D, G.Good z d p q u

theorem exactUpTo_high (hz : diagId S ≤ z.deg) : G.ExactUpTo D z := by
  intro d p q P _ _ x _
  have hd := P.width.on
  obtain ⟨r,-,hr⟩ := bound_diag ((hd.add hd).add hd)
  obtain ⟨n,hn⟩ := exists_nat_gt r
  refine ⟨n,G.high P (hr.trans ?_) x⟩
  rw [Op.deg_pow]
  apply le_trans _ (nsmul_le_nsmul_right hz n)
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_le_smul_of_nonneg_right hn.le (diagId_nonneg S)

variable {G}

theorem chase_sat (dom : Domain S D) (hz : 0 ≤ z.deg)
    (V : Pair a s t) (good : ∀ u ∈ D, G.Good z a s t u)
    (H : Pair d p q) (hu : u ∈ D) (hx : G.Here (u+d+d) x)
    (hs : HitZ z p q (s • x)) (ht : HitZ z p q (t • x)) : HitZ z p q x := by
  obtain ⟨n,hs',ht'⟩ := hs.both ht
  rw [smul_comm] at hs' ht'
  have hw : u + (z^n).deg ∈ D := dom.add hu (z^n).width (by rw [Op.deg_pow]; exact nsmul_nonneg hz n)
  exact HitZ.of_pow (chase V H (good _ hw) ((hx.smul _).congr (by abel)) hs' ht')

theorem exactUpTo_of_good (dom : Domain S D) (hz : 0 ≤ z.deg)
    (V : Pair a s t) (good : ∀ u ∈ D, G.Good z a s t u)
    (hs : G.ExactUpTo D (z*s)) (ht : G.ExactUpTo D (z*t)) :
    G.ExactUpTo D z := by
  intro d p q H u hu x hx
  obtain ⟨m,hm⟩ := (hs H u hu x hx).split_mul
  obtain ⟨n,hn⟩ := (ht H u hu x hx).split_mul
  refine cancel_pow (fun y => ∃ v ∈ D, G.Here (v+d+d) y)
    ?_ ?_ m n ⟨u,hu,hx⟩ hm hn
  · rintro y ⟨v,hv,hy⟩
    have hva := dom.add hv V.width V.step.nonneg
    exact ⟨⟨_,hva,(hy.smul' V.fst).congr (by abel)⟩,
           ⟨_,hva,(hy.smul' V.snd).congr (by abel)⟩⟩
  · rintro y ⟨v,hv,hy⟩
    exact chase_sat dom hz V good H hv hy

structure Shift (S : Finset ℕ) (B : Set (HMat ℕ)) (d : HMat ℕ) : Prop where
  width : d.Width S
  nonneg : 0 ≤ d
  mem {u : HMat ℕ} : u ∈ B → u+d ∈ B

theorem Shift.zero : Shift S B 0 := ⟨.zero,le_rfl,fun hu => by simpa⟩

theorem Shift.add (ha : Shift S B a) (hd : Shift S B d) :
    Shift S B (a+d) where
  width := ha.width.add hd.width
  nonneg := add_nonneg ha.nonneg hd.nonneg
  mem hu := by rw [← add_assoc]; exact hd.mem (ha.mem hu)

theorem Shift.nsmul (ha : Shift S B a) (n : ℕ) : Shift S B (n • a) := by
  induction n with
  | zero => simpa using (Shift.zero (S := S) (B := B))
  | succ n ih => rw [succ_nsmul]; exact ih.add ha

def Strong (G : Grading T S M) (B : Set (HMat ℕ)) (z : Op T S)
    (a : HMat ℕ) (s t : Op T S) (u : HMat ℕ) : Prop :=
  ∀ ⦃d⦄, Shift S B d → G.Good z a s t (u+d)

theorem Strong.good (h : G.Strong B z a s t u) : G.Good z a s t u := by
  simpa using h .zero

theorem Strong.add (h : G.Strong B z a s t u) (hd : Shift S B d) :
    G.Strong B z a s t (u+d) := by
  intro e he; rw [add_assoc]; exact h (hd.add he)

theorem Strong.iterate (V : Pair a s t) (ha : Shift S B a) (hz : Shift S B z.deg)
    (h : G.Strong B z a s t u) (n : ℕ)
    (hx : G.Here (u + n • a + a + a) x) :
    HitZ z (s^(n+1)) t x := by
  induction n generalizing u x with
  | zero =>
    rw [zero_smul, add_zero] at hx
    simpa using h.good x hx
  | succ n ih =>
    obtain ⟨k,hk⟩ := h (ha.nsmul (n+1)) x hx
    have shift : Shift S B (z^k).deg := by rw [Op.deg_pow]; exact hz.nsmul k
    have hx' : G.Here ((u + (z^k).deg + n • a + a + a) + a) (z^k • x) :=
      (hx.smul _).congr (by rw [succ_nsmul]; abel)
    obtain ⟨y,w,hy,-,e⟩ := hx'.split V hk
    apply HitZ.of_pow (n := k)
    rw [e, pow_succ']
    exact ((ih (h.add shift) hy).extend s).add ((Hit.right _ _ w).sat z)

theorem Strong.step (V : Pair a s t) (ha : Shift S B a) (hz : Shift S B z.deg)
    (dom : Domain S D) (ex : G.ExactUpTo D (z*s))
    (hu : u ∈ D) (H : Pair d p q)
    (h : G.Strong B z a s t (u+d)) :
    G.Good z a s t (u+d+d) := by
  intro x hx
  -- Horizontal surjectivity up to z*s.
  have hu' : u+a+a ∈ D := dom.add (dom.add hu ha.width ha.nonneg) ha.width ha.nonneg
  obtain ⟨n,hn⟩ := ex H _ hu' x (hx.congr (by abel))
  rw [mul_pow, mul_smul] at hn
  have hx' : G.Here ((u+d+(z^n).deg) + n • a + a + a + d) (z^n • s^n • x) :=
    ((hx.smul _).smul _).congr (by rw [Op.deg_pow (p := s), V.fst]; abel)
  obtain ⟨y,w,hy,hw,e⟩ := hx'.split H hn
  -- The lifts are vertically divisible enough to cancel the power of s.
  have h' := h.add (d := (z^n).deg) (by rw [Op.deg_pow]; exact hz.nsmul n)
  apply (G.reg V).reduce_sat n
  apply HitZ.of_pow (n := n)
  rw [e]
  exact ((h'.iterate V ha hz n hy).smul p).add ((h'.iterate V ha hz n hw).smul q)

theorem vertical (grid : Grid S B)
    (V : Pair a s t) (ha : Shift S B a) (hz : Shift S B z.deg)
    (ex : G.ExactUpTo (hull S B) (z*s))
    (base : ∀ u ∈ B, G.Good z a s t u) :
    ∀ u ∈ hull S B, G.Good z a s t u := by
  suffices ∀ u ∈ hull S B, G.Strong B z a s t u from fun u hu => (this u hu).good
  refine grid.propagate_hull ?_ ?_
  · intro u hu r hr
    exact base _ (hr.mem hu)
  · intro u hu d hon hs ih r hr
    obtain ⟨p,q,H⟩ := exists_pair T hon hs
    rw [show u+d+d+r = u+r+d+d by abel]
    apply Strong.step V ha hz grid.hull ex (grid.hull.add hu hr.width hr.nonneg) H
    rw [add_right_comm]
    exact ih.add hr

structure Basic (G : Grading T S M) (B : Set (HMat ℕ))
    (a : HMat ℕ) (s t : Op T S) : Prop extends Pair a s t where
  shift : Shift S B a
  surj (u : HMat ℕ) : u ∈ B → ∀ x : M, G.Here (u+a+a) x → Hit s t x

theorem Basic.descend (h : G.Basic B a s t) (grid : Grid S B) (hz : Shift S B z.deg)
    (hs : G.ExactUpTo (hull S B) (z*s)) (ht : G.ExactUpTo (hull S B) (z*t)) :
    G.ExactUpTo (hull S B) z := by
  have good := vertical grid h.toPair h.shift hz hs
    (fun u hu x hx => (h.surj u hu x hx).sat z)
  exact exactUpTo_of_good grid.hull hz.nonneg h.toPair good hs ht

def Axes (G : Grading T S M) (B : Set (HMat ℕ)) : Prop :=
  ∀ i ∈ S, ∃ q : ℚ, ∃ s t, 0 < q ∧ G.Basic B (q • diagId {i}) s t

theorem surj (grid : Grid S B) (axes : G.Axes B)
    (P : Pair d p q) (hu : u ∈ hull S B) (hx : G.Here (u+d+d) x) :
    Hit p q x := by
  suffices key : G.ExactUpTo (hull S B) 1 from (key P u hu x hx).one
  let Q := fun d => Shift S B d → ∀ z : Op T S, z.deg = d → G.ExactUpTo (hull S B) z
  refine axis_descent (P := Q) (on_diagId S) ?_ ?_ 0 (on_zero _) Shift.zero 1 rfl
  · rintro _ hi _ z rfl
    exact G.exactUpTo_high hi
  · intro i hi
    obtain ⟨r,s,t,hr,H⟩ := axes i hi
    refine ⟨r,hr,?_⟩
    rintro _ ih hz z rfl
    exact H.descend grid hz
      (ih (hz.add H.shift) _ (by rw [Op.deg_mul, H.fst]))
      (ih (hz.add H.shift) _ (by rw [Op.deg_mul, H.snd]))

end Grading
end Conjectures.Bsd.TowerUnified.Pen.Proof
