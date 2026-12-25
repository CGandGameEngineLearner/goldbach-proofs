import Mathlib
import Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV.M14Edge

/-!
ShaAV EdgeCollisionV port part 15/20 (8 upstream modules).
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Factor ===
/-!
## Restricting fresh probes to a test bin

Old and fresh flats glue, so masses multiply and the probe lattice
maps into the segment.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real MeasureTheory

universe u
variable [FlagTheory.{u}] {L : Type u} [RankLat L]
  (S : BlockSystem L) {A B : Set ℕ} {U V : L} {x y : F L} {a : ℝ}

lemma mass_inf (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    (hu : U ∈ S.lattice A) (hv : V ∈ S.lattice B)
    (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    mass a (cadd x y) (U ⊓ V) = mass a x U * mass a y V := by
  obtain ⟨F,hs,fx,fy,fu,fv⟩ := S.flat_rect h hx hy
    (S.on_indic.mpr hu) (S.on_indic.mpr hv)
  have fuv : indic (U ⊓ V) ∈ F := hs.patch.inf_mem fu fv
  obtain ⟨μ,m⟩ := hs.scores
  have hi := S.indepFun hs m h
    ((S.measurable_score fu (S.on_indic.mpr hu)).mul ((S.measurable_score fx hx).const_mul a).exp)
    ((S.measurable_score fv (S.on_indic.mpr hv)).mul ((S.measurable_score fy hy).const_mul a).exp)
  rw [mass_eq hs m (hs.flat.cadd_mem fx fy) (cx.cadd cy) fuv ha,
    mass_eq hs m fx cx fu ha, mass_eq hs m fy cy fv ha]
  refine (integral_congr_ae ?_).trans
    (hi.integral_mul_eq_mul_integral (by fun_prop) (by fun_prop))
  filter_upwards [m.ae_cadd fx fy, m.ae_ind fu, m.ae_ind fv, m.ae_inf fu fv]
    with ω hxy h₁ h₂ h₃
  have e : indic (U ⊓ V) = indic U ⊓ indic V := ind_inf _ _
  simp only [Pi.mul_apply, e, h₃, hxy, mul_add, exp_add]
  rcases h₁ with h₁|h₁ <;> rcases h₂ with h₂|h₂ <;> rw [h₁,h₂] <;> simp

lemma mass_sort {F} (hs : MaxFlat F) (hx : x ∈ F) (cx : Capped x)
    (hu : indic U ∈ F) (hv : indic V ∈ F) (a : ℝ) :
    mass a x (U ⊓ V) + mass a x (U ⊔ V) = mass a x U + mass a x V := by
  unfold mass pot indic
  rw [ind_inf, ind_sup, ← mul_add, ← mul_add, hs.flat.pair_sort hu hv (heat_mem a hs hx cx)]

lemma flat_seg (x : F L) (I : Seg L) :
    ∃ F, MaxFlat F ∧ x ∈ F ∧ indic I.fst ∈ F ∧ indic I.snd ∈ F := by
  obtain ⟨F,hs,f,g⟩ := chains_flat (antitone_cut x).isChain_range
    (IsChain.pair I.fst_le_snd)
  exact ⟨F,hs, hs.of_cuts fun t => f _ ⟨t,rfl⟩, g _ (by simp), g _ (by simp)⟩

lemma mass_factor (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (hv : V ∈ S.lattice B) (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    mass a (cadd x y) (I.res V) - mass a (cadd x y) I.fst =
      I.d (mass a x) * mass a y V := by
  obtain ⟨_,hs,fx,fl,fu⟩ := flat_seg x I
  obtain ⟨_,ht,fy,fv⟩ := exists_maxFlat_pair y (indic V)
  obtain ⟨F,hr,f,g⟩ := S.flat h hs.flat ht.flat
  have hi : indic (I.snd ⊓ V) ∈ F :=
    hr.patch.inf_mem (f _ fu (S.on_indic.mpr hu)) (g _ fv (S.on_indic.mpr hv))
  have e := mass_sort hr (hr.flat.cadd_mem (f _ fx hx) (g _ fy hy)) (cx.cadd cy)
    (f _ fl (S.on_indic.mpr hl)) hi a
  rw [← inf_assoc, inf_eq_left.mpr I.fst_le_snd,
    mass_inf S h hx hy hl hv cx cy ha,
    mass_inf S h hx hy hu hv cx cy ha] at e
  rw [Seg.res, inf_comm V]
  unfold Seg.d
  linarith

lemma mass_total_factor (h : Disjoint A B) (hx : S.On A x) (hy : S.On B y)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (cx : Capped x) (cy : Capped y) (ha : a ≠ 0) :
    I.d (mass a (cadd x y)) = I.d (mass a x) * mass a y ⊤ := by
  simpa [Seg.d] using mass_factor S h hx hy hl hu (S.lattice B).top_mem cx cy ha

lemma mass_res (h : Disjoint A B) (hx : S.On A x)
    {I : Seg L} (hl : I.fst ∈ S.lattice A) (hu : I.snd ∈ S.lattice A)
    (hv : V ∈ S.lattice B) (cx : Capped x) (ha : a ≠ 0) :
    mass a x (I.res V) - mass a x I.fst = I.d (mass a x) * len V := by
  simpa [mass_zero ha] using
    mass_factor S h hx (S.on_zero B) hl hu hv cx capped_zero ha

lemma res_probe_sup (h : Disjoint A B)
    {I : Seg L} (he : I.snd ∈ S.lattice A)
    (hu : U ∈ S.lattice B) (hv : V ∈ S.lattice B) :
    I.res (U ⊔ V) = I.res U ⊔ I.res V := by
  have e := S.on_indic.mpr he
  obtain ⟨_,hs,fe,fu,-,fv⟩ := S.flat_rect h e (S.on_indic.mpr hu) e (S.on_indic.mpr hv)
  have d : I.snd ⊓ (U ⊔ V) = I.snd ⊓ U ⊔ I.snd ⊓ V := hs.patch.distrib fe fu fv
  unfold Seg.res
  rw [inf_comm, d, inf_comm U, inf_comm V]
  rw [sup_sup_sup_comm I.fst, sup_idem]

omit [FlagTheory.{u}] in
lemma Seg.res_res {T : Type*} [Lattice T] [IsModularLattice T]
    {J I : Seg T} (h : J ≤ I) (x : T) :
    J.res (I.res x) = J.res x := by
  unfold res
  rw [sup_inf_assoc_of_le _ (h.1.trans J.fst_le_snd), inf_assoc, inf_eq_right.mpr h.2,
      ← sup_assoc, sup_eq_left.mpr h.1]

end OAI.NumberTheory.ShaFiniteness.Thermal
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Factor ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rare.Amp ===
/-!
# Amplification and special rare bit pairs
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Rare

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] {m : Meter X}

lemma amplify (ht : m.Tensor) {A B : Type*} {z : TapeBits → A} (hz : Balanced z)
    (f g : A → B) (hf : Balanced (fun w => f (z w))) (hg : Balanced (fun w => g (z w)))
    (n : ℕ) :
    ∃ v : TapeBits → Fin n → A, Balanced v ∧
      Balanced (fun w i => f (v w i)) ∧ Balanced (fun w i => g (v w i)) ∧
      dist (m.read (fun w i => f (v w i))) (m.read (fun w i => g (v w i))) ^ 2 =
        n * dist (m.read (fun w => f (z w))) (m.read (fun w => g (z w))) ^ 2 := by
  induction n with
  | zero =>
      refine ⟨fun _ => Fin.elim0, balanced_subsingleton _, balanced_subsingleton _,
        balanced_subsingleton _, ?_⟩
      simp [m.read_subsingleton]
  | succ n ih =>
      obtain ⟨v,hv,hfv,hgv,e⟩ := ih
      let a : ℕ ↪ ℕ := ⟨(2*·), by intro i j eq; dsimp at eq; omega⟩
      let b : ℕ ↪ ℕ := ⟨(2*·+1), by intro i j eq; dsimp at eq; omega⟩
      have d : Disjoint (a '' Set.univ) (b '' Set.univ) := by
        rw [Set.disjoint_left]
        rintro _ ⟨i,_,rfl⟩ ⟨j,_,eq⟩
        change 2*j+1=2*i at eq
        omega
      have ez := dep_rename (dependsOn_univ z) a
      have ev := dep_rename (dependsOn_univ v) b
      let p w : Fin (n+1) → A := Fin.cons (z (w ∘ a)) (v (w ∘ b))
      let k := Fin.consEquiv (fun _ : Fin (n+1) => B)
      have ek (u : A → B) :
          (fun w i => u (p w i)) =
          (fun w => k (u (z (w ∘ a)), fun i => u (v (w ∘ b) i))) := by
        funext w i
        cases i using Fin.cases <;> simp [p,k]
      refine ⟨p, ((hz.rename a).prod (hv.rename b) ez ev d).equiv
        (Fin.consEquiv (fun _ => A)), ?_⟩
      have fa := dep_map ez f
      have ga := dep_map ez g
      have fb := dep_map ev (fun t i => f (t i))
      have gb := dep_map ev (fun t i => g (t i))
      have fp := (hf.rename a).prod (hfv.rename b) fa fb d
      have gp := (hg.rename a).prod (hgv.rename b) ga gb d
      rw [ek, ek g]
      refine ⟨fp.equiv k, gp.equiv k, ?_⟩
      rw [m.read_equiv fp, m.read_equiv gp, m.read_prod fp, m.read_prod gp,
        ht.dist_sq d (m.ch_read fp.fst fa) (m.ch_read gp.fst ga)
          (m.ch_read fp.snd fb) (m.ch_read gp.snd gb),
        m.dist_read_rename hf hg, m.dist_read_rename hfv hgv, e, Nat.cast_succ]
      ring

private def flip (d : Bool) : Equiv.Perm Bool where
  toFun x := x ^^ d
  invFun x := x ^^ d
  left_inv x := by cases x <;> cases d <;> decide
  right_inv x := by cases x <;> cases d <;> decide

variable {n : ℕ}

private def xor (d : Fin n → Bool) : Equiv.Perm (Fin n → Bool) :=
  Equiv.piCongrRight (fun i => flip (d i))

private lemma row {A : Type*} {r : TapeBits → A} {x y : TapeBits → Fin n → Bool}
    (m : Meter X) (hn : 0 < n)
    (hx : Balanced (fun w => (x w, r w))) (hy : Balanced (fun w => (y w, r w)))
    (g : A → Fin n → Bool)
    (h : ∀ w, y w = x w ∨ y w = xor (g (r w)) (x w)) :
    dist (m.read (fun w => (x w, r w))) (m.read (fun w => (y w, r w))) ≤
      2 * √(rate X) := by
  classical
  let d a := if g a = fun _ => false then fun _ => true else g a
  have hd (a) : d a ≠ fun _ => false := by
    unfold d
    split
    · intro e
      simpa using congrFun e ⟨0, hn⟩
    · assumption
  refine dist_involution m hx hy (fun t => (xor (d t.2) t.1, t.2)) ?_ ?_ ?_
  · rintro ⟨v,a⟩
    exact Prod.ext ((xor (d a)).symm_apply_apply v) rfl
  · rintro ⟨v,a⟩ e
    refine hd a (funext fun i => ?_)
    have l : v i = (v i ^^ d a i) := congrFun (congrArg Prod.fst e) i
    cases hv : v i <;> simpa [hv] using l.symm
  · intro w
    rcases h w with e|e
    · left; simp [e]
    by_cases k : g (r w) = fun _ => false
    · left
      rw [e, k]
      exact Prod.ext (funext fun i => Bool.xor_false _) rfl
    · right; simpa [d,k]

variable {A : Type*}

private lemma block [Finite A] (m : Meter X)
    (a : A) (hn : 0 < n) (hn' : 2 * n ≤ Nat.card A)
    {x y : TapeBits → Fin n → Bool} (rc : TapeBits → (Fin n → A) × (Fin n → A))
    (hx : Balanced (fun w => (x w, rc w)))
    (D : ((Fin n → A) × (Fin n → A)) → Fin n → Bool)
    (hd : ∀ z i, D z i = true → z.1 i = a ∧ z.2 i = a)
    (e : ∀ w, y w = xor (D (rc w)) (x w)) :
    dist (m.read x) (m.read y) ≤ 4 * √(rate X) := by
  obtain ⟨p,g,hg⟩ := packing a hn' D hd
  let r w := (p (rc w)).1
  let c w := (p (rc w)).2
  have bx : Balanced (fun w => (x w,r w,c w)) :=
    hx.equiv (Equiv.prodCongr (Equiv.refl _) p)
  let k := Equiv.prodCongrLeft (fun z => xor (D (p.symm z)))
  have ek (w) : (y w,r w,c w) = k (x w,r w,c w) := by
    refine Prod.ext ?_ rfl
    change y w = xor (D (p.symm (p (rc w)))) (x w)
    rw [p.symm_apply_apply,e]
  have fy : Balanced (fun w => (y w,r w,c w)) := (funext ek).symm ▸ bx.equiv k
  have eq (w) : y w = x w ∨
      (y w = xor (g (r w)) (x w) ∧ y w = xor (g (c w)) (x w)) := by
    rw [e]
    by_cases h : D (rc w) = fun _ => false
    · left
      rw [h]
      exact funext fun _ => Bool.xor_false _
    · right
      simp [r,c,(hg _ h).1,(hg _ h).2]
  rw [show (4:ℝ) = 2 + 2 by norm_num, add_mul]
  refine (dist_payload m bx k ek).trans (add_le_add ?_ ?_)
  · exact row m hn (bx.equiv (Equiv.prodAssoc ..).symm).fst
      (fy.equiv (Equiv.prodAssoc ..).symm).fst g fun w => (eq w).imp_right And.left
  · let swap := Equiv.prodCongr (Equiv.refl (Fin n → Bool))
      (Equiv.prodComm (Fin n → A) (Fin n → A))
    exact row m hn ((bx.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst
      ((fy.equiv swap).equiv (Equiv.prodAssoc ..).symm).fst g
      fun w => (eq w).imp_right And.right

lemma square_pair (ht : m.Tensor) (k : ℕ) (hn : 0 < n) (hn' : 2 * n ≤ 2 ^ k) :
    ∃ x y : TapeBits → Bool, Balanced x ∧ Balanced y ∧
      prob (fun w => x w ≠ y w) = ((2^k)^2)⁻¹ ∧
      n * dist (m.read x) (m.read y) ^ 2 ≤ (4 * √(rate X)) ^ 2 := by
  let A := Fin (2 ^ k)
  let a : A := ⟨0, pow_pos (by decide) _⟩
  have ca : Nat.card A = 2 ^ k := Nat.card_fin _
  have card : Nat.card (Bool × A × A) = 2 ^ (1 + (k + k)) := by
    rw [Nat.card_prod, Nat.card_prod, ca, pow_add, pow_add, pow_one,
      Nat.card_eq_fintype_card, Fintype.card_bool]
  obtain ⟨z,-⟩ := Reg.exists_disjoint card ∅
  let d (t : A × A) := decide (t = (a,a))
  let g (t : Bool × A × A) := flip (d t.2) t.1
  have hy : Balanced (fun w => g (z w)) :=
    (z.balanced.equiv (Equiv.prodCongrLeft fun t => flip (d t))).fst
  refine ⟨_,_,z.balanced.fst,hy,?_,?_⟩
  · have e (t : Bool × A × A) : t.1 ≠ g t ↔ t.2 = (a,a) := by
      rcases t with ⟨b,t⟩
      by_cases h : t = (a,a) <;> cases b <;> simp [g,d,h,flip]
    rw [prob_congr (fun w => e (z w)), z.balanced.snd.prob_eq, Nat.card_prod, ca]
    simp [sq]
  obtain ⟨v,hv,-,-,e⟩ := amplify ht z.balanced Prod.fst g z.balanced.fst hy n
  rw [← e]
  let rc (w) := (fun i => (v w i).2.1, fun i => (v w i).2.2)
  refine pow_le_pow_left₀ dist_nonneg (block m a hn (ca.symm ▸ hn') rc ?_
    (fun t i => d (t.1 i,t.2 i)) ?_ (fun _ => rfl)) _
  · exact (hv.equiv (Equiv.arrowProdEquivProdArrow ..)).equiv
      (Equiv.prodCongr (Equiv.refl _) (Equiv.arrowProdEquivProdArrow ..))
  · simp [d]

end OAI.NumberTheory.ShaFiniteness.Rare
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rare.Amp ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Rays ===
/-!
# Cell readings for the edge star
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : Param) := Fin u.d → ℤ
abbrev Key (u : Param) := Fin u.d → u.Γ

variable {u : Param} {X : Type*} [Flags X]
  (m : Meter X) (p : Packet u) (q : Key u) (e : Dir u)

/-- Tag paired with the digit. -/
def joint (w : TapeBits) := (p.tag q e w, p.b w)

lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

lemma joint_dep : DependsOn (joint p q e) p.bits :=
  dep_prod (p.tag_dep q e) (p.b.dep.mono p.b_subset)

/-- Code compressing directions to the small alphabet at each cell. -/
def code : u.Γ := ∑ i, e i • q i

lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [Packet.tag, tag, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [Packet.tag, tag, p.m.dep h]

def root := m.f u (joint p q 0)

def point := m.f u (p.tag q e)

def bit := m.f u p.b

def cell : Option u.Γ → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u (p.balanced_tag q e) (p.tag_dep q e)

lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u (p.balanced_tag q 0) (tag_base p q)

lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u p.b.balanced p.b.dep

lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

/-- The root can equivalently be formed from any direction.
No translation or wrap error needed -- the pair of readings gives exactly the
same partition of tape outcomes. -/
lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u (balanced ..))

lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u p.b.balanced, hn, one_mul, one_pow, Nat.card_fin]
  exact div_self u.h_pos.ne'

lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    show Real.log u.r = u.h from rfl, div_self u.h_pos.ne', Real.toNNReal_one]

lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    refine ⟨_, ?_, rfl⟩
    change ((u.g/u.h).toNNReal:ℝ) ≤ _
    have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
    have hX1 : (1 : ℝ) ≤ u.X := by change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow
    have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
    have htbig : (1e20 : ℝ) ≤ u.t := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big]
    have hXP : u.X ^ 2 ≤ u.P := by
      dsimp [Param.P]; simp only [← pow_mul]; exact pow_le_pow_right₀ hX1 (by decide)
    have hg : u.g ≤ u.P := by
      rw [u.g_eq]; unfold Param.B; push_cast
      have h40 : (40000000000 : ℝ) ≤ u.X := by linarith only [htX, htbig]
      calc (200 : ℝ) * 200000000 * u.h ≤ 40000000000 * u.X := by linarith only [hh]
        _ ≤ u.X * u.X := mul_le_mul_of_nonneg_right h40 u.X_pos.le
        _ = u.X ^ 2 := (sq u.X).symm
        _ ≤ u.P := hXP
    have hh2 : 2 ≤ u.h := by
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
      have ht10 : (10 : ℝ) ≤ u.t := by linarith only [htbig]
      change 2 ≤ Real.log u.X; rw [hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith only [hlog2, ht10]
    have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u
    have hnn : 0 ≤ u.g / u.h := div_nonneg u.g_pos.le u.h_pos.le
    have hnn2 : 0 ≤ (u.g + u.h) / u.h := div_nonneg (add_pos u.g_pos u.h_pos).le u.h_pos.le
    rw [Real.coe_toNNReal _ (by first | exact hnn | exact hnn2), div_le_iff₀ u.h_pos]
    nlinarith only [hg, hh2, hP2, u.h_pos]
  | none =>
    rw [cell, root, m.law_f u (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_, rfl⟩
    change (((u.g + u.h)/u.h).toNNReal:ℝ) ≤ _
    have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
    have hX1 : (1 : ℝ) ≤ u.X := by change (1 : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast Nat.one_le_two_pow
    have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
    have htbig : (1e20 : ℝ) ≤ u.t := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big]
    have hXP : u.X ^ 2 ≤ u.P := by
      dsimp [Param.P]; simp only [← pow_mul]; exact pow_le_pow_right₀ hX1 (by decide)
    have hg : u.g ≤ u.P := by
      rw [u.g_eq]; unfold Param.B; push_cast
      have h40 : (40000000000 : ℝ) ≤ u.X := by linarith only [htX, htbig]
      calc (200 : ℝ) * 200000000 * u.h ≤ 40000000000 * u.X := by linarith only [hh]
        _ ≤ u.X * u.X := mul_le_mul_of_nonneg_right h40 u.X_pos.le
        _ = u.X ^ 2 := (sq u.X).symm
        _ ≤ u.P := hXP
    have hh2 : 2 ≤ u.h := by
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
      have ht10 : (10 : ℝ) ≤ u.t := by linarith only [htbig]
      change 2 ≤ Real.log u.X; rw [hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith only [hlog2, ht10]
    have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u
    have hnn : 0 ≤ u.g / u.h := div_nonneg u.g_pos.le u.h_pos.le
    have hnn2 : 0 ≤ (u.g + u.h) / u.h := div_nonneg (add_pos u.g_pos u.h_pos).le u.h_pos.le
    rw [Real.coe_toNNReal _ (by first | exact hnn | exact hnn2), div_le_iff₀ u.h_pos]
    nlinarith only [hg, hh2, hP2, u.h_pos]

lemma displ_add_left [ScoreTheory X] (x y : X) :
    displ x (cadd x y) = displ 0 y := by
  obtain ⟨_, h, hx, hy⟩ := exists_maxFlat_pair x y
  obtain ⟨μ, law⟩ := h.scores
  have e := law.map_diff hx (h.flat.cadd_mem hx hy)
  have f := law.map_eval hy
  rw [ENNReal.ofReal_one, one_smul] at e f
  rw [← e, ← f]
  refine MeasureTheory.Measure.map_congr ((law.ae_cadd hx hy).mono fun ω hw => ?_)
  dsimp only
  rw [hw, add_sub_cancel_left]

lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, displ_add_left, bit_law _ _ hn, gaussianReal_map_neg, neg_zero]

lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Rays ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Stars ===
/- Modified from ShaFiniteness.Edge.Stars; see also credits in ShaFiniteness. -/

/-!
# Stars over a tensor model

In the edge proof we will use a family of stars, one per cell, whose points
are indexed by the small alphabet `Γ`. Pricing then gives a much bigger star.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops

variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {Γ : Type} {ι : Type}

/-- Price a ray family, picking a cellwise endpoint according to each codeword. -/
def starV (T : TensorModel s) (code : V → ι → Γ) (x : V → Option Γ → s.X)
    (l : Option ι) : s.X :=
  T.phi (fun v => x v (l.map (code v)))

/-- Single-register input to thermal packing; rays are already normalized.
`none` means the root. -/
structure StarsV (T : TensorModel s) (p : Param) (Γ ι : Type) where
  code : V → ι → Γ
  x : V → Option Γ → s.X
  center (v c) : len (x v c) = 0
  gaussian (v c) : ∃ V : NNReal, (V:ℝ) ≤ p.P ∧ displ 0 (x v c) = gaussianReal 0 V
  diff (v c) : displ (x v none) (x v (some c)) = gaussianReal 0 1
  radius (i) : 1 - 1/p.P^2000 ≤ dist (starV T code x none) (starV T code x (some i))
  bits : ℕ → Set ℕ
  disj : Pairwise (fun i j => Disjoint (bits i) (bits j))
  copy : ℕ → Gate
  ch (j v c) : s.meter.Ch (bits j) (s.meter.act (copy j) (x v c))

namespace StarsV
variable (D : StarsV T p Γ ι)

abbrev ray := starV T D.code D.x

lemma regular (l) : Regular p (D.ray l) where
  norm := s.normalized
  center := by simp [ray, starV, T.law.trace, D.center]
  upper := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    exact (Bnd.gaussian one_pos hg).weaken (by linarith [p.P_pos])
  lower := by
    rw [← T.law.zero]
    refine Bnd.phi T one_pos fun v => ?_
    obtain ⟨V, hv, hg⟩ := D.gaussian v (l.map (D.code v))
    have hg' : displ (D.x v (l.map (D.code v))) 0 = gaussianReal 0 V := by
      rw [← displ_rev, hg, gaussianReal_map_neg, neg_zero]
    exact (Bnd.gaussian one_pos hg').weaken (by linarith [p.P_pos])

/-- Rounded rays for thermal packing. -/
def probe (l) := mesh p (D.ray l)

lemma dist_probe (l) : dist (D.ray l) (D.probe l) ≤ δ p :=
  (D.regular l).dist_mesh

lemma cap (l) : InCap (-(p.P^2)) (p.P^2) (D.probe l) :=
  mesh_cap p s.normalized _

lemma ray_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.ray l)) := by
  rw [ray, starV, ← T.law.act]
  exact T.phi_on (fun v => D.ch j v _)

lemma probe_on (j l) : T.block.On (D.bits j) (s.meter.act (D.copy j) (D.probe l)) := by
  intro t
  rw [cut_gateAct]
  let A := T.block.lattice (D.bits j)
  let e := s.meter.action (D.copy j)
  refine mesh_cut p (D.ray l) (fun U => e U ∈ A) ?_ ?_ ?_ t
  · rw [e.toPush.top]
    exact A.top_mem
  · rw [e.toPush.bot]
    exact A.bot_mem
  · intro s
    have h := D.ray_on j l s
    rw [cut_gateAct] at h
    exact h

lemma probe_act_cap (j l) : Capped (s.meter.act (D.copy j) (D.probe l)) := by
  apply Simple.capped
  refine ((mesh_simple p (D.ray l)).finite.image (s.meter.action (D.copy j))).subset ?_
  rintro _ ⟨t, rfl⟩
  rw [cut_gateAct]
  exact ⟨_,⟨_,rfl⟩,rfl⟩

lemma probe_radius (i) :
    1 - 1/p.P^1000 ≤ dist (D.probe none) (D.probe (some i)) ^ 2 := by
  have h := (D.radius i).trans ((dist_triangle4 (D.ray none) (D.probe none)
    (D.probe (some i)) (D.ray (some i))).trans (add_le_add
      (add_le_add (D.dist_probe none) le_rfl) ((dist_comm ..).trans_le (D.dist_probe _))))
  have : 2 * (1/p.P^2000 + 2 * δ p) ≤ 1/p.P^1000 := by
    have hδ := Edge.δ_le_div_pow p 2000 (by decide)
    have h6 : (6 : ℝ) ≤ p.P := by linarith only [Edge.P_ge_ten p]
    calc 2 * (1/p.P^2000 + 2 * δ p) ≤ 2 * (1/p.P^2000 + 2 * (1/p.P^2000)) := by gcongr
      _ = 6 / p.P^2000 := by ring
      _ ≤ 1 / p.P^1000 := Edge.c_div_P_pow p h6 (by decide)
  linarith [sq_nonneg (dist (D.probe none) (D.probe (some i)) - 1)]

end StarsV
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Stars ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Edge.Cluster ===
/-!
# Clusters for thermal packing

The main price moment bound for block sums will survive rounding. For this,
a cluster keeps both the sum of rounded rays and cellwise data for a companion
block of the original, unrounded rays -- preserving the product identity.
The two sums are related by a low-temperature, low-budget moment bound.
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Edge

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory Ops Filter Topology

/-- Temperature in the original moment estimate (the rest goes to errors). -/
def θ (p : Param) : ℝ := 1 - 2 * δ p

lemma θ_half (p : Param) : 1/2 ≤ θ p := by
  unfold θ
  have h1 := δ_le_div_pow p 1 (by decide)
  have h2 : (4 : ℝ) ≤ p.P := by linarith only [P_ge_ten p]
  have h3 : (1 : ℝ) / p.P ^ 1 ≤ 1 / 4 := by
    rw [pow_one]; exact one_div_le_one_div_of_le (by norm_num) h2
  linarith

lemma θ_pos (p : Param) : 0 < θ p := lt_of_lt_of_le (by norm_num) (θ_half p)

namespace Stars
variable [FlagTheory.{1}] {V K : Type} [Fintype V] {w : V → ℝ}
  {s : Site w K} {T : TensorModel s} {p : Param} {ι : Type}

/-- Cluster of rounded and unrounded block sums, with moment bounds. -/
structure Cluster (D : Stars T p ι) (B : ℝ) (A : Set ℕ) (X : Option ι → s.X) where
  x : V → Option p.Γ → s.X
  nn : 0 ≤ B
  ch (v c) : s.meter.Ch A (x v c)
  diff (v c) : Bnd (x v none) (x v (some c)) (θ p) (B/(2*θ p))
  cap (l) : Capped (X l)
  supp (l) : T.block.On A (X l)
  upper (l) : Bnd (star T D.code x l) (X l) (δ p) (δ p * B)
  lower (l) : Bnd (X l) (star T D.code x l) (δ p) (δ p * B)

variable {D : Stars T p ι} {B B' : ℝ} {A A' : Set ℕ} {X X' : Option ι → s.X}

lemma empty (D : Stars T p ι) (A) : Nonempty (D.Cluster 0 A (fun _ => 0)) := by
  have e (l) : star T D.code (fun _ _ => 0) l = 0 := T.law.zero
  exact ⟨{
    x := fun _ _ => 0
    nn := le_rfl
    ch _ _ := s.meter.ch_zero _
    diff _ _ := by rw [zero_div]; exact Bnd.self s.normalized (θ_pos p) _
    cap _ := capped_zero
    supp _ := T.block.on_zero _
    upper _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
    lower _ := by rw [e, mul_zero]; exact Bnd.self s.normalized (δ_pos p) _
  }⟩

lemma Cluster.cell_on (C : D.Cluster B A X) (v c) : T.block.On A (C.x v c) :=
  T.ch_on (C.ch v c)

lemma Cluster.star_on (C : D.Cluster B A X) (l) : T.block.On A (star T D.code C.x l) :=
  T.phi_on (fun v => C.ch v _)

lemma Cluster.add (C : D.Cluster B A X) (C' : D.Cluster B' A' X') (hd : Disjoint A A')
    {E} (hA : A ⊆ E) (hA' : A' ⊆ E) :
    Nonempty (D.Cluster (B+B') E (fun l => cadd (X l) (X' l))) := by
  have e (l) : star T D.code (fun v c => cadd (C.x v c) (C'.x v c)) l =
      cadd (star T D.code C.x l) (star T D.code C'.x l) :=
    T.phi_add hd (fun v => C.ch v _) (fun v => C'.ch v _)
  exact ⟨{
    x v c := cadd (C.x v c) (C'.x v c)
    nn := add_nonneg C.nn C'.nn
    ch v c := ((C.ch v c).cadd (C'.ch v c) hd).mono (Set.union_subset hA hA')
    diff v c := by
      rw [add_div]
      exact (C.diff v c).add (C'.diff v c) hd (C.cell_on v _) (C.cell_on v _)
        (C'.cell_on v _) (C'.cell_on v _)
    cap l := (C.cap l).cadd (C'.cap l)
    supp l := ((C.supp l).mono hA).cadd ((C'.supp l).mono hA')
    upper l := by
      rw [e, mul_add]
      exact (C.upper l).add (C'.upper l) hd (C.star_on l) (C.supp l) (C'.star_on l) (C'.supp l)
    lower l := by
      rw [e, mul_add]
      exact (C.lower l).add (C'.lower l) hd (C.supp l) (C.star_on l) (C'.supp l) (C'.star_on l)
  }⟩

lemma scaled (D : Stars T p ι) (v c) {a : ℝ} (ha : 0 ≤ a) :
    Bnd (dil a (D.x v none)) (dil a (D.x v (some c))) (θ p) (a^2/(2*θ p)) := by
  refine ⟨θ_pos p, moment_dil ha ?_⟩
  rw [D.diff, show a^2/(2*θ p)/θ p = ((1:NNReal):ℝ) * ((θ p)⁻¹ * a)^2/2 by
    rw [NNReal.coe_one]; ring]
  exact Moment.gaussian ..

/-- Single-register clusters for sufficiently small weights, simultaneously
for the finitely many legs and all fresh copies. -/
lemma fresh [Finite ι] (D : Stars T p ι) :
    ∃ η : ℝ, 0 < η ∧ ∀ (j : ℕ) {a}, 0 < a → a ≤ η →
      Nonempty (D.Cluster (a^2) (D.bits j) (fun l => dil a (s.meter.act (D.copy j) (D.probe l)))) := by
  obtain ⟨η, hη, hk⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    (eventually_all.mpr (fun l => (D.regular l).cost_mesh))
  refine ⟨η, hη, fun j a ha ha' => ?_⟩
  have k := hk (x := a) (by simpa [Real.dist_eq, abs_of_pos ha])
  have e (l) : star T D.code (fun v c => dil a (s.meter.act (D.copy j) (D.x v c))) l =
      s.meter.act (D.copy j) (dil a (D.ray l)) := by
    rw [star, T.dilate, T.law.act, ← gateAct_dil]
    rfl
  exact ⟨{
    x v c := dil a (s.meter.act (D.copy j) (D.x v c))
    nn := sq_nonneg _
    ch v c := (D.ch j v c).dil _
    diff v c := by
      rw [←gateAct_dil, ←gateAct_dil]
      exact (D.scaled v c ha.le).act _
    cap l := (D.probe_act_cap j l).dil _
    supp l := (D.probe_on j l).dil _
    upper l := by rw [e, ← gateAct_dil]; exact (k l ha.le).1.act _
    lower l := by rw [e, ← gateAct_dil]; exact (k l ha.le).2.act _
  }⟩

end Stars
end OAI.NumberTheory.ShaFiniteness.Edge
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Edge.Cluster ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Probe ===
/-!
## Moving a probe into its register
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal.Input
open OAI.NumberTheory.HeckeWeil.AR

universe u
variable {p : Param} {ι : Type} [FlagTheory.{u}] {L : Type u} [RankLat L] (D : Input p ι L)

/-- Cuts supported on the abstract probe. -/
def base : CompleteSublattice L :=
  ⨅ j, (D.S.lattice {j}).comap (D.copy j).toOrderIso

lemma base_iff {U} : U ∈ D.base ↔ ∀ j, D.copy j U ∈ D.S.lattice {j} :=
  SubLat.Family.mem_iInf

lemma copy_on_base {U} (h : U ∈ D.base) (j) : D.copy j U ∈ D.S.lattice {j} :=
  D.base_iff.mp h j

def send (j : ℕ) : F L → F L := pushF (D.copy j)

section
variable (j : ℕ)

lemma cut_send (x t) : cut (D.send j x) t = D.copy j (cut x t) :=
  Push.cut_push (Y := F L) (X := F L) (D.copy j).toPush x t

lemma send_zero : D.send j 0 = 0 :=
  Push.push_zero (X := F L) (Y := F L) (D.copy j).toPush

lemma send_anchor (r) : D.send j (anchor r) = anchor r :=
  Push.push_anchor (X := F L) (Y := F L) (D.copy j).toPush r

lemma send_dil (r x) : D.send j (dil r x) = dil r (D.send j x) :=
  Push.push_dil (X := F L) (Y := F L) (D.copy j).toPush r x

lemma send_shift (x r) : D.send j (shift x r) = shift (D.send j x) r :=
  Push.push_shift (X := F L) (Y := F L) (D.copy j).toPush x r

lemma send_ind (U) : D.send j (indic U) = indic (D.copy j U) :=
  Push.push_ind (X := F L) (Y := F L) (D.copy j).toPush U

lemma send_mono : Monotone (D.send j) :=
  Push.push_mono (X := F L) (Y := F L) (D.copy j).toPush

lemma pair_send (x y) : pair (D.send j x) (D.send j y) = pair x y :=
  (Embed.pair_push (X := F L) (Y := F L) (D.copy j).embed x y).trans (one_mul _)

lemma send_on {x : F L} (h : Lives D.base x) : D.S.On {j} (D.send j x) := by
  intro t
  rw [cut_send]
  exact D.copy_on_base (h t) j

variable {x : F L}

lemma send_bound {a b} (h : InCap a b x) : InCap a b (D.send j x) := by
  have hl := D.send_mono j h.1
  have hu := D.send_mono j h.2
  rw [send_anchor] at hl hu
  exact ⟨hl,hu⟩

lemma send_cap (h : Capped x) : Capped (D.send j x) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨a,b,D.send_bound j h⟩

lemma send_heat (a : ℝ) (h : Capped x) : D.send j (heat a x) = heat a (D.send j x) := by
  refine cut_ext (fun t => ?_)
  unfold heat
  rw [cut_send, cut_rescore (heatFn_mono a) h,
      cut_rescore (heatFn_mono a) (D.send_cap j h)]
  simp_rw [cut_send, map_iInf]

lemma mass_send (a : ℝ) (h : Capped x) (U) :
    mass a (D.send j x) (D.copy j U) = mass a x U := by
  unfold mass pot
  rw [← send_ind, ← D.send_heat j a h, pair_send]

end

lemma probe_lives (l) : Lives D.base (D.probe l) := by
  intro t
  refine D.base_iff.mpr (fun j => ?_)
  rw [← cut_send]
  exact D.copy_on j l t

lemma probe_bound (l) : InCap (-M p) (M p) (D.probe l) := D.bounded l

lemma probe_cap (l) : Capped (D.probe l) := (D.bounded l).capped

/-- The lab used for a fresh increment. -/
def reg (j : ℕ) : Lab p ι L where
  x l := D.send j (D.probe l)
  cap l := D.send_cap j (D.probe_cap l)

lemma reg_bound (j l) : InCap (-M p) (M p) ((D.reg j).x l) :=
  D.send_bound j (D.probe_bound l)

def box (k : ℕ) : CompleteSublattice L := D.S.lattice (Set.Iio k)

lemma box_mono : Monotone D.box := fun _ _ h => D.S.mono (Set.Iio_subset_Iio h)

lemma single_box {j k : ℕ} (h : j < k) : D.S.lattice {j} ≤ D.box k :=
  D.S.mono (Set.singleton_subset_iff.mpr h)

lemma reg_supported {j k : ℕ} (h : j < k) : (D.reg j).Supported (D.box k) :=
  fun l => Lives.mono (D.single_box h) (D.copy_on j l)

end OAI.NumberTheory.ShaFiniteness.Thermal.Input
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Thermal.Flag.Probe ===

-- === BEGIN OAI.NumberTheory.ShaFiniteness.Flags.Rare ===
section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {X : Type*} [Flags X] {m : Meter X} {ρ : ℝ} {ι α : Type*}

namespace Rare

private lemma target (ht : m.Tensor) (h : 0 < ρ) (h' : ρ ≤ 1 / 4) :
    ∃ x y : TapeBits → Bool, Balanced x ∧ Balanced y ∧
      ρ ≤ prob (fun w => x w ≠ y w) ∧ prob (fun w => x w ≠ y w) ≤ 1 / 2 ∧
      dist (m.read x) (m.read y) ≤ 8 * √(rate X) * √√ρ := by
  have a : 1 ≤ 1 / (2 * √ρ) := by
    rw [le_div_iff₀ (by positivity)]
    have : √ρ ≤ 1 / 2 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith)
    linarith
  obtain ⟨k,hk,k'⟩ := exists_nat_pow_near a (show (1:ℝ) < 2 by norm_num)
  rw [le_div_iff₀ (by positivity), ← mul_assoc, ← pow_succ] at hk
  rw [div_lt_iff₀ (by positivity), pow_succ] at k'
  obtain ⟨x,y,hx,hy,p,d⟩ := square_pair ht (k+1) (n := 2^k) (by positivity)
    (by rw [pow_succ'])
  refine ⟨x,y,hx,hy,?_,?_,?_⟩
  · rw [p, ← one_div, le_div_iff₀ (by positivity), mul_comm, ← Real.sq_sqrt h.le,
      ← mul_pow]
    exact (pow_le_pow_left₀ (by positivity) hk 2).trans (by norm_num)
  · rw [p, ← one_div]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have hh : (2:ℝ) ≤ 2^(k+1) := le_self_pow₀ (by norm_num) (by simp)
    nlinarith
  · rw [Nat.cast_pow, Nat.cast_ofNat] at d
    apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 2^k by positivity)
    refine d.trans ?_
    rw [mul_pow (8*_ : ℝ), Real.sq_sqrt (Real.sqrt_nonneg _)]
    convert mul_le_mul_of_nonneg_left k'.le (sq_nonneg (4 * √(rate X))) using 1 <;> ring

/-- Mixes split flags; only chamber rules needed. -/
structure Mixer (m : Meter X) (mix : (ι → X) → X) : Prop where
  add : ∀ {x y : ι → X}, (∀ i, m.Ch Set.univ (x i)) → (∀ i, m.Ch Set.univ (y i)) →
    mix (fun i => cadd (x i) (y i)) = cadd (mix x) (mix y)
  gates : ∀ (g : ι → Gate) {x y : X}, m.Ch Set.univ x → m.Ch Set.univ y →
    dist (mix (fun i => m.act (g i) x)) (mix (fun i => m.act (g i) y)) = dist x y

variable {mix : (ι → X) → X} (hm : Mixer m mix)

include hm

private lemma mixer_bit (ht : m.Tensor)
    {r s : ι → TapeBits → Bool} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      16 * √(rate X) * √√ρ := by
  rcases le_or_gt ρ 0 with h0 | h0
  · have e : r = s := by
      ext i w
      exact (not_not.mp ((prob_zero_iff
        (((hr i).isLocal.prod (hs i).isLocal).map (fun z => z.1 ≠ z.2))).mp
        (((h i).trans h0).antisymm (prob_nonneg _)) w))
    rw [e, dist_self]
    positivity
  rw [show (16:ℝ) = 8 + 8 by norm_num, add_mul, add_mul]
  rcases le_or_gt ρ (1/4) with h1 | h1
  · obtain ⟨x,y,hx,hy,p,p',d⟩ := target ht h0 h1
    choose t bt et et' using fun i => (hr i).exists_middle_bit (hs i)
      ((hx.isLocal.prod hy.isLocal).map (fun z => z.1 ≠ z.2)) p'
      ((h i).trans (by linarith))
    have step (r : ι → TapeBits → Bool) (hr : ∀ i, Balanced (r i))
        (e : ∀ i, prob (fun w => r i w ≠ t i w) = prob (fun w => x w ≠ y w)) :
        dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (t i))) ≤
          8 * √(rate X) * √√ρ := by
      choose g eg eg' using fun i => (hr i).exists_gate_bit (bt i) hx hy (e i)
      rw [← hm.gates g (m.ch_read hx (dependsOn_univ _))
        (m.ch_read hy (dependsOn_univ _))] at d
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        fun i => m.act_read (g i) hy (bt i) (by simp [eg'])] at d
      exact d
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr et) (step _ hs et'))
  · have step (r : ι → TapeBits → Bool) (hr : ∀ i, Balanced (r i)) :
        dist (mix (fun i => m.read (r i))) (mix (fun _ => 0)) ≤
          8 * √(rate X) * √√ρ := by
      have hx := balanced_bit 0
      choose g eg using fun i => (hr i).exists_gate hx
      have d := hm.gates g (m.ch_read hx (dependsOn_univ _)) (m.ch_zero _)
      simp_rw [fun i => m.act_read (g i) hx (hr i) (by simp [eg]),
        Meter.act, gateAct_zero] at d
      rw [d]
      refine le_trans (b := √(rate X)) ?_ ?_
      · apply Real.le_sqrt_of_sq_le
        rw [← size, m.size_read_sq hx, Nat.card_eq_fintype_card,
          Fintype.card_bool, Nat.cast_ofNat]
        exact mul_le_of_le_one_right rate_nonneg
          ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
      · have hh : 1 / 8 ≤ √√ρ :=
          Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le (by linarith))
        rw [mul_right_comm]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
    exact (dist_triangle_right ..).trans (add_le_add (step _ hr) (step _ hs))

private lemma mixer_bits (ht : m.Tensor) (n : ℕ)
    {r s : ι → TapeBits → Fin n → Bool} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      n * (16 * √(rate X) * √√ρ) := by
  induction n with
  | zero => simp [m.read_subsingleton]
  | succ n ih =>
      let e := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm
      have eq (r : ι → TapeBits → Fin (n+1) → Bool) (hr : ∀ i, Balanced (r i)) :
          mix (fun i => m.read (r i)) =
            cadd (mix (fun i => m.read (fun w => (e (r i w)).1)))
                 (mix (fun i => m.read (fun w => (e (r i w)).2))) := by
        rw [← hm.add
          (fun i => m.ch_read ((hr i).equiv e).fst (dependsOn_univ _))
          (fun i => m.ch_read ((hr i).equiv e).snd (dependsOn_univ _))]
        refine congrArg mix (funext fun i => (m.read_equiv (hr i) e).symm.trans ?_)
        exact m.read_prod (r := fun w => (e (r i w)).1) (s := fun w => (e (r i w)).2)
          ((hr i).equiv e)
      rw [eq _ hr, eq _ hs, Nat.cast_succ, add_mul, one_mul, add_comm (↑n * _ : ℝ)]
      refine (dist_cadd_le ..).trans (add_le_add
        (mixer_bit hm ht (fun i => ((hr i).equiv e).fst) (fun i => ((hs i).equiv e).fst) ?_)
        (ih (fun i => ((hr i).equiv e).snd) (fun i => ((hs i).equiv e).snd) ?_))
      all_goals
        intro i
        refine le_trans (prob_mono ?_) (h i)
        intro w ne eq
        exact ne (by rw [eq])

lemma Mixer.dist_le [Nonempty ι] (ht : m.Tensor)
    {r s : ι → TapeBits → α} (hr : ∀ i, Balanced (r i)) (hs : ∀ i, Balanced (s i))
    (h : ∀ i, prob (fun w => r i w ≠ s i w) ≤ ρ) :
    dist (mix (fun i => m.read (r i))) (mix (fun i => m.read (s i))) ≤
      100 * √(rate X) * Real.log (Nat.card α) * √√ρ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨n,hn⟩ := (hr i).card_pow_two
  have := (hr i).finite
  obtain ⟨e⟩ : Nonempty (α ≃ (Fin n → Bool)) :=
    Finite.card_eq.mp (by simp [hn])
  simp_rw [← fun i => m.read_equiv (hr i) e, ← fun i => m.read_equiv (hs i) e]
  refine (mixer_bits hm ht n (fun i => (hr i).equiv e) (fun i => (hs i).equiv e)
    (by simpa)).trans ?_
  rw [hn, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  have le : 16 ≤ 100 * Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]
  convert mul_le_mul_of_nonneg_right le
    (show 0 ≤ n * √(rate X) * √√ρ by positivity) using 1 <;> ring

end Rare

set_option maxHeartbeats 800000 in
lemma Meter.Tensor.dist_read_le (ht : m.Tensor)
    {r s : TapeBits → α} (hr : Balanced r) (hs : Balanced s)
    (h : prob (fun w => r w ≠ s w) ≤ ρ) :
    dist (m.read r) (m.read s) ≤
      100 * √(rate X) * Real.log (Nat.card α) * √√ρ := by
  have hm : Rare.Mixer m (fun x : Unit → X => x ()) := {
    add := fun _ _ => rfl
    gates := fun _ {_ _} _ _ => dist_gateAct .. }
  exact hm.dist_le ht (fun _ => hr) (fun _ => hs) (fun _ => h)

end OAI.NumberTheory.ShaFiniteness
end
end

-- === END OAI.NumberTheory.ShaFiniteness.Flags.Rare ===

-- === BEGIN OAI.NumberTheory.ShaAV.SF.Edge.Rays ===
/- Modified from ShaFiniteness.Edge.Rays; see also credits in ShaFiniteness. -/

/-!
# Cell readings for the edge star
-/

section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.EdgeV

open OAI.NumberTheory.HeckeWeil.AR ProbabilityTheory

abbrev Dir (u : ParamV) := Fin u.d → ℤ
abbrev Key (u : ParamV) := Fin u.d → u.Γ

variable {u : ParamV} {X : Type*} [Flags X]
  (m : Meter X) (p : PacketV u) (q : Key u) (e : Dir u)

/-- Tag paired with the digit. -/
def joint (w : TapeBits) := (p.tag q e w, p.b w)

lemma balanced : Balanced (joint p q e) := (p.balanced_retag q e).snd

lemma joint_dep : DependsOn (joint p q e) p.bits :=
  dep_prod (p.tag_dep q e) (p.b.dep.mono p.b_subset)

/-- Code compressing directions to the small alphabet at each cell. -/
def code : u.Γ := ∑ i, e i • q i

lemma tag_code (w) :
    p.tag q e w = p.tag q 0 w + (p.b w : ℤ) • code q e := by
  simp only [PacketV.tag, tagV, Pi.zero_apply, mul_zero, add_zero, add_smul, mul_smul,
    Finset.sum_add_distrib, code, Finset.smul_sum]
  abel

lemma tag_base : DependsOn (p.tag q 0) p.m.bits := by
  intro x y h
  simp [PacketV.tag, tagV, p.m.dep h]

def root := m.f u.base (joint p q 0)

def point := m.f u.base (p.tag q e)

def bit := m.f u.base p.b

def cell : Option u.Γ → X
  | none => root m p q
  | some c => point m p q (Function.invFun (code q) c)

lemma point_ch : m.Ch p.bits (point m p q e) :=
  m.ch_f u.base (p.balanced_tag q e) (p.tag_dep q e)

lemma base_ch : m.Ch p.m.bits (point m p q 0) :=
  m.ch_f u.base (p.balanced_tag q 0) (tag_base p q)

lemma bit_ch : m.Ch p.b.bits (bit m p) :=
  m.ch_f u.base p.b.balanced p.b.dep

lemma cell_ch : ∀ c, m.Ch p.bits (cell m p q c)
  | none => m.ch_f u.base (balanced ..) (joint_dep ..)
  | some _ => point_ch ..

lemma cell_center (c) : len (cell m p q c) = 0 := by
  cases c <;> exact m.len_f ..

lemma cell_code : cell m p q (some (code q e)) = point m p q e := by
  rw [cell, point, point]
  refine congrArg (m.f u.base) (funext fun w => ?_)
  rw [tag_code _ _ e, tag_code, Function.apply_invFun_apply (f := code q)]

/-- The root can equivalently be formed from any direction.
No translation or wrap error needed -- the pair of readings gives exactly the
same partition of tape outcomes. -/
lemma split : root m p q = cadd (point m p q e) (bit m p) := by
  have eq := m.f_congr u.base (balanced p q 0) (balanced p q e) (fun x y => by
    rw [joint, joint, joint, joint, tag_code p q e x, tag_code p q e y]
    simp only [Prod.mk.injEq, and_congr_left_iff]
    intro h; rw [h, add_left_inj])
  exact eq.trans (m.f_prod u.base (balanced ..))

lemma bit_size (hn : rate X = 1) : size (bit m p) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [bit, m.size_f_sq u.base p.b.balanced, hn, one_mul, one_pow, Nat.card_fin]
  exact div_self u.h_pos.ne'

lemma bit_law (hn : rate X = 1) : displ 0 (bit m p) = gaussianReal 0 1 := by
  rw [bit, m.law_f u.base p.b.balanced, hn, ENNReal.ofReal_one, one_smul, Nat.card_fin,
    show Real.log u.r = u.h from rfl, div_self u.h_pos.ne', Real.toNNReal_one]

lemma cell_law (hn : rate X = 1) (c) :
    ∃ V : NNReal, (V:ℝ) ≤ u.P ∧ displ 0 (cell m p q c) = gaussianReal 0 V := by
  cases c with
  | some _ =>
    rw [cell, point, m.law_f u.base (p.balanced_tag ..), hn, ENNReal.ofReal_one, one_smul]
    refine ⟨_, ?_, rfl⟩
    change ((u.g/u.h).toNNReal:ℝ) ≤ _
    have hg : u.g ≤ u.P := by
      rw [u.g_eq]; unfold ParamV.steps ParamV.stride Param.B
      have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_bounds.2
      have ht1 : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
      have hYt : (u.Y : ℝ) ≤ u.t := by
        have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
        have h2 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        rw [Real.rpow_one] at h2; exact h1.trans h2
      have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
      have hX1 : (1 : ℝ) ≤ u.X := ht1.trans htX
      have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
      have hdimX : (u.dim : ℝ) ≤ u.X := hdim.trans (hYt.trans htX)
      have hXt : (1e20 : ℝ) ≤ u.X := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big, htX]
      have hXP : u.X ^ 4 ≤ u.P := by rw [u.P_eq]; exact pow_le_pow_right₀ hX1 (by omega)
      push_cast
      have h1 : 100 * (1 + (u.dim : ℝ)) * 200000000 * (2 * (u.dim : ℝ)) * u.h ≤ 80000000000 * u.X ^ 3 := by
        have hs1 : (1 + (u.dim : ℝ)) ≤ 2 * u.X := by linarith only [hdimX, hX1]
        have hhnn : 0 ≤ u.h := u.h_pos.le
        have h2 : (1 + (u.dim : ℝ)) * (u.dim : ℝ) * u.h ≤ (2 * u.X) * u.X * u.X := by gcongr
        nlinarith only [h2]
      have h2 : (80000000000 : ℝ) * u.X ^ 3 ≤ u.X ^ 4 := by
        have h8 : (80000000000 : ℝ) ≤ u.X := by linarith only [hXt]
        nlinarith only [h8, pow_pos u.X_pos 3]
      exact h1.trans (h2.trans hXP)
    have hh2 : 2 ≤ u.h := by
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
      have ht10 : (10 : ℝ) ≤ u.t := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big]
      change 2 ≤ Real.log u.X; rw [hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith only [hlog2, ht10]
    have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u.big
    have hnn : 0 ≤ u.g / u.h := div_nonneg u.g_pos.le u.h_pos.le
    have hnn2 : 0 ≤ (u.g + u.h) / u.h := div_nonneg (add_pos u.g_pos u.h_pos).le u.h_pos.le
    rw [Real.coe_toNNReal _ (by first | exact hnn | exact hnn2), div_le_iff₀ u.h_pos]
    nlinarith only [hg, hh2, hP2, u.h_pos]
  | none =>
    rw [cell, root, m.law_f u.base (balanced ..), hn, ENNReal.ofReal_one, one_smul, Nat.card_prod,
      Nat.card_fin, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast (Nat.card_pos (α := u.Γ)).ne')
        (by exact_mod_cast u.r_pos.ne')]
    refine ⟨_, ?_, rfl⟩
    change (((u.g + u.h)/u.h).toNNReal:ℝ) ≤ _
    have hg : u.g ≤ u.P := by
      rw [u.g_eq]; unfold ParamV.steps ParamV.stride Param.B
      have hdim : (u.dim : ℝ) ≤ u.Y := by exact_mod_cast u.dim_bounds.2
      have ht1 : (1 : ℝ) ≤ u.t := by exact_mod_cast u.t_pos
      have hYt : (u.Y : ℝ) ≤ u.t := by
        have h1 : (u.Y : ℝ) ≤ (u.t : ℝ) ^ (1e-8 : ℝ) := u.y_small
        have h2 : (u.t : ℝ) ^ (1e-8 : ℝ) ≤ (u.t : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
        rw [Real.rpow_one] at h2; exact h1.trans h2
      have htX : (u.t : ℝ) ≤ u.X := by change (u.t : ℝ) ≤ u.r; rw [u.r_eq]; exact_mod_cast (Nat.lt_two_pow_self (n := u.t)).le
      have hX1 : (1 : ℝ) ≤ u.X := ht1.trans htX
      have hh : u.h ≤ u.X := by change Real.log u.X ≤ u.X; linarith only [Real.log_le_sub_one_of_pos u.X_pos]
      have hdimX : (u.dim : ℝ) ≤ u.X := hdim.trans (hYt.trans htX)
      have hXt : (1e20 : ℝ) ≤ u.X := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big, htX]
      have hXP : u.X ^ 4 ≤ u.P := by rw [u.P_eq]; exact pow_le_pow_right₀ hX1 (by omega)
      push_cast
      have h1 : 100 * (1 + (u.dim : ℝ)) * 200000000 * (2 * (u.dim : ℝ)) * u.h ≤ 80000000000 * u.X ^ 3 := by
        have hs1 : (1 + (u.dim : ℝ)) ≤ 2 * u.X := by linarith only [hdimX, hX1]
        have hhnn : 0 ≤ u.h := u.h_pos.le
        have h2 : (1 + (u.dim : ℝ)) * (u.dim : ℝ) * u.h ≤ (2 * u.X) * u.X * u.X := by gcongr
        nlinarith only [h2]
      have h2 : (80000000000 : ℝ) * u.X ^ 3 ≤ u.X ^ 4 := by
        have h8 : (80000000000 : ℝ) ≤ u.X := by linarith only [hXt]
        nlinarith only [h8, pow_pos u.X_pos 3]
      exact h1.trans (h2.trans hXP)
    have hh2 : 2 ≤ u.h := by
      have hlog2 : (0.69 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
      have hr : u.X = ((2 ^ u.t : ℕ) : ℝ) := by change (u.r : ℝ) = _; rw [u.r_eq]
      have ht10 : (10 : ℝ) ≤ u.t := by linarith only [Real.add_one_le_exp (1e100 : ℝ), u.t_big]
      change 2 ≤ Real.log u.X; rw [hr, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]; nlinarith only [hlog2, ht10]
    have hP2 : (2 : ℝ) ≤ u.P := Edge.P_ge_two u.big
    have hnn : 0 ≤ u.g / u.h := div_nonneg u.g_pos.le u.h_pos.le
    have hnn2 : 0 ≤ (u.g + u.h) / u.h := div_nonneg (add_pos u.g_pos u.h_pos).le u.h_pos.le
    rw [Real.coe_toNNReal _ (by first | exact hnn | exact hnn2), div_le_iff₀ u.h_pos]
    nlinarith only [hg, hh2, hP2, u.h_pos]

lemma point_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) :
    displ (root m p q) (point m p q e) = gaussianReal 0 1 := by
  rw [← displ_rev, split m p q e, Edge.displ_add_left, bit_law _ _ hn,
    gaussianReal_map_neg, neg_zero]

lemma cell_diff [ScoreTheory X] [LawTheory X] (hn : rate X = 1) (c) :
    displ (cell m p q none) (cell m p q (some c)) = gaussianReal 0 1 :=
  point_diff m p q _ hn

end OAI.NumberTheory.ShaFiniteness.EdgeV
end
end

-- === END OAI.NumberTheory.ShaAV.SF.Edge.Rays ===

end Conjectures.Bsd.ShaAvImpossibleV1EdgeCollisionV
