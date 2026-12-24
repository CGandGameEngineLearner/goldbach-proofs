import Conjectures.Goldbach.DswStepGammaProgression.Laps

/- Sailing -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

lemma Morph.twist (h : F.Morph Q X.atPoint) (a : ℕ) :
    F.Morph Q (X.twist a).atPoint where
  edge b x := by rw [Family.twist_at,smul_apply,smul_apply,map_smul,h.edge]
  proj b x := by rw [Family.twist_at,smul_apply,smul_apply,map_smul,h.proj]
  sign b x := by rw [Family.twist_at,smul_apply,smul_apply,map_smul,h.sign]

lemma Morph.tensor (h : F.Morph Q X.atPoint) (g : E.Morph Q Y.atPoint) :
    (F.product E).Morph Q (X.pairWith Y).atPoint where
  edge b := by
    let a := teichLift p b
    suffices (X.pairWith Y).atPoint a * ((F.product E).move a) =
        (F.product E).move (a^Q) * (X.pairWith Y).atPoint a from DFunLike.congr_fun this
    have hm (c : ℂ_[p]) (x : Sp p w) (y : Sp p v) :
        (F.product E).move c (pair x y) =
        pair (F.move c x) y + pair (F.G x) (E.move c y) := by
      change (weave F.D F.G E.D - c • weave F.A F.G E.A) _ = _
      rw [sub_apply,smul_apply,wv,wv,move,move,sub_apply,sub_apply,smul_apply,smul_apply,ps,qs,
        ← left_apply (c • _) y,← right_apply (F.G x) (c • _),smul_add]
      simp only [map_smul,left_apply,right_apply]
      abel
    apply by_pairs
    intro x y
    simp only [a,mul_apply_eq_comp,Family.at_pair,hm,map_add,act,h.edge,g.edge,h.sign]
  sign b := by
    let a := teichLift p b
    suffices (X.pairWith Y).atPoint a * kron F.G E.G =
        kron F.G E.G * (X.pairWith Y).atPoint a from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    simp only [a,mul_apply_eq_comp,Family.at_pair,act,h.sign,g.sign]
  proj b := by
    let a := teichLift p b
    suffices (X.pairWith Y).atPoint a * kron F.R E.R =
        kron F.R E.R * (X.pairWith Y).atPoint a from DFunLike.congr_fun this
    apply by_pairs
    intro x y
    simp only [a,mul_apply_eq_comp,Family.at_pair,act,h.proj,g.proj]

variable (L : W.Loop Q)

lemma Morph.chain (h : F.Morph Q X.atPoint) :
    L.lap X * F.edge W = F.edge W * L.lap X := by
  have hs (n : ℕ) : L.send * W.shift^n * W.shift = L.send * W.shift^(n+1) := by
    rw [pow_succ,mul_assoc]
  have hv (n : ℕ) : W.shift * (L.send * W.shift^n) = L.send * W.shift^(n+Q) := by
    rw [← mul_assoc,← L.move,mul_assoc,← pow_add,add_comm]
  apply by_entries
  intro i j
  rw [Frame.edge,vary,mul_sub,sub_mul]
  simp only [up,lin,Window.Loop.lap,Window.Loop.wind,Finset.sum_mul,Finset.mul_sum,Joint.mul,
    mul_one,one_mul,hs,hv,Interpolate.entry_minus,Interpolate.entry_sum,Joint.entry]
  exact Interpolate.continue_on (fun n => matrixEntry (L.send * W.shift^n) i.1 j.1) X.ex _ _ _ _
    (fun a => Interpolate.read_eq X F.D F.A i.2 j.2 _ (ContinuousLinearMap.ext (h.edge a)))

lemma lap_comm (D : Endo p w)
    (h : ∀ a : Bar p, ∀ x, X.atPoint (teichLift p a) (D x) = D (X.atPoint (teichLift p a) x)) :
    L.lap X * up W D = up W D * L.lap X := by
  rw [L.unveil,mul_assoc,Interpolate.plain X D W Q (fun a => ContinuousLinearMap.ext (h a)),
    ← mul_assoc,← mul_assoc,up,Joint.mul,Joint.mul,mul_one,mul_one,one_mul,one_mul]

lemma Morph.commG (h : F.Morph Q X.atPoint) :
    L.lap X * up W F.G = up W F.G * L.lap X := lap_comm L F.G h.sign
lemma Morph.commR (h : F.Morph Q X.atPoint) :
    L.lap X * up W F.R = up W F.R * L.lap X := lap_comm L F.R h.proj

lemma Morph.commH {κ : ℂ_[p]} (h : F.Morph Q X.atPoint)
    (hc : X.Covariant Q (Family.offset F.Y κ)) :
    L.lap X * F.axis W κ = (Q:ℂ_[p]) • (F.axis W κ * L.lap X) := by
  have he : kron L.turn (1 : Endo p w) * joint W.H (Family.offset F.Y κ) =
      joint W.H (Family.offset F.Y κ) * kron L.turn (1 : Endo p w) := by
    rw [joint,mul_add,add_mul,Joint.mul,Joint.mul,Joint.mul,Joint.mul,L.deriv]
    simp only [one_mul,mul_one]
  rw [axis,← mul_assoc,h.commR,mul_assoc,L.unveil,mul_assoc,Joint.global_horizontal W hc,
    mul_smul_comm,mul_smul_comm,← mul_assoc (kron L.turn _),he]
  simp only [mul_assoc]
end Frame
end Interior
end GammaProg
end
end

/- Control -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

structure Check (F : Frame p w) (X : Family p w A)
    (W : Window p B) (z : ℂ_[p]) : Prop where
  small : W.r ≤ 2
  powers : ∀ a, W.r ^ X.ex a ≤ 2
  limit : ∃ (P : Endo p w) (ε : ℝ), 0 ≤ ε ∧ ‖z^2‖ * Real.sqrt (32*ε) < 1 ∧
    Approx W (F.A.comp F.h) P ε ∧ ∀ a, ‖X.op a - P.comp (X.op a)‖ ≤ ε

lemma Prepared.ready_all (h : F.Prepared) (X : Family p w A) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : Endo p w, (∀ a, ‖X.op a - P.comp (X.op a)‖ ≤ ε) ∧
      Available fun f : Scene p => Approx f.W (F.A.comp F.h) P ε := by
  let s (a : A) := (Filter.eventually_cofinite.mp ((X.nu a).eventually (gt_mem_nhds hε))).toFinset
  obtain ⟨G,hg,hc⟩ := h.reference
  obtain ⟨t,ht,hs⟩ := hg.extend (univ.biUnion s)
  refine ⟨truncProj t,?_,hc.gates hg hs hε⟩
  intro a
  apply norm_sub_truncProj_comp_le _ _ hε.le
  intro i hi
  by_contra hh
  exact hi (ht (mem_biUnion.mpr ⟨a,mem_univ _,by simpa [s] using not_lt.mpr (le_of_not_ge hh)⟩))

theorem Prepared.control (h : F.Prepared) (X : Family p w A) (z : ℂ_[p]) :
    Available fun f : Scene p => F.Check X f.W z := by
  let b := (‖z^2‖+1)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have ht : ‖z^2‖ * Real.sqrt (32*(b^2/32)) < 1 := by
    rw [mul_div_cancel₀ _ (by norm_num : (32:ℝ) ≠ 0),Real.sqrt_sq hb.le]
    unfold b
    rw [← div_eq_mul_inv,div_lt_one (by positivity)]
    linarith
  obtain ⟨P,he,hg⟩ := h.ready_all X (by positivity : 0 < b^2/32)
  have hr : ∀ᶠ r : ℝ in 𝓝 1, r ≤ 2 ∧ ∀ a, r ^ X.ex a ≤ 2 := by
    apply (eventually_le_nhds (by norm_num : (1:ℝ) < 2)).and
    apply eventually_all.mpr
    intro a
    exact ((continuousAt_id.pow (X.ex a)).tendsto).eventually
      (ge_mem_nhds (by simp))
  exact ((Available.near (p:=p) hr).joint hg).monotone fun f hf =>
    ⟨hf.1.1,hf.1.2,P,b^2/32,by positivity,ht,hf.2,he⟩

variable (L : W.Loop Q)

lemma send_bound (a : ℕ) (ha : W.r^a ≤ 2) : ‖L.send * W.shift^a‖ ≤ 2 := by
  have hu : ‖W.U Q‖ ≤ 1 := WeightedC0.norm_mkCLM_le _ _ _ _
  have hl : ‖L.send‖ ≤ 1 := (norm_mul_le _ _).trans (one_bound L.le_one (norm_nonneg _) hu)
  apply (norm_mul_le _ _).trans
  refine (mul_le_of_le_one_left (norm_nonneg _) hl).trans (le_trans ?_ ha)
  clear ha
  induction a with
  | zero =>
    rw [pow_zero,pow_zero]
    exact ContinuousLinearMap.norm_id_le
  | succ a ih =>
    rw [pow_succ,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih W.shift_bound (norm_nonneg _)
      (pow_nonneg W.pos.le _))

lemma wind_bound (X : Family p w A) {ε : ℝ} (hε : 0 ≤ ε) (he : ∀ a, ‖X.op a‖ ≤ ε)
    (hr : ∀ a, W.r ^ X.ex a ≤ 2) : ‖L.lap X‖ ≤ 2 * ε := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [Window.Loop.lap,Window.Loop.wind,sum_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun a _ => ?_
  exact ContinuousLinearMap.le_of_opNorm_le _ ((Joint.bound _ _).trans
    (mul_le_mul (send_bound L _ (hr a)) (he a) (norm_nonneg _) (by norm_num))) x

lemma sub_kron (U : Endo p v) (V D : Endo p w) :
    kron U (V-D) = kron U V - kron U D := by
  apply by_pairs
  intro x y
  rw [sub_apply,act,act,act,sub_apply,qs]

lemma thin_norm {ε : ℝ} (hε : 0 ≤ ε) {P : Endo p w}
    (he : ∀ a, ‖X.op a - P.comp (X.op a)‖ ≤ ε)
    (hr : ∀ a, W.r ^ X.ex a ≤ 2) (x : Sp p (cross W.w w)) :
    ‖L.lap X x - up W P (L.lap X x)‖ ≤ 2 * ε * ‖x‖ := by
  let Y : Family p w A := ⟨X.ex,fun a => X.op a - P * X.op a,
    fun a => (X.nu a).sub ((X.nu a).comp_left P)⟩
  have hy : L.lap Y = L.lap X - up W P * L.lap X := by
    simp only [Window.Loop.lap,Window.Loop.wind,up,Finset.mul_sum,Joint.mul,one_mul,Y,
      sub_kron,sum_sub_distrib]
  have hh := wind_bound L Y hε he hr
  rw [hy] at hh
  exact ContinuousLinearMap.le_of_opNorm_le _ hh x

variable {z : ℂ_[p]} [Fintype B] {Z : Submodule ℂ_[p] (Sp p (cross W.w w))}

theorem small_approx {u : Sp p (cross W.w w)} {ε : ℝ} (F : Frame p w) {X : Endo p w} (hg : Approx W (F.A.comp F.h) X ε)
    (hc : F.edge W u = 0) (hf : F.Free (readout W u)) :
    ∃ z, (∀ n, ‖W.read w n (u - F.edge W z)‖ ≤ max ‖u - up W X u‖ (ε*‖u‖)) ∧
        ‖u - F.edge W z‖ ≤ W.r * (2*‖u‖) := by
  obtain ⟨y,hy,he⟩ := hg u
  refine ⟨up W F.h y,?_,?_⟩
  · have ht := residual (z:=u) (y:=y) F.split (F.free_at (is_closed hc) hf)
    intro n
    refine (ht n).trans ?_
    rw [← sub_add_sub_cancel u (up W X u)]
    exact (WeightedC0.norm_add_le_max _ _).trans (max_le_max le_rfl he)
  refine (Splice.nonarch _ _).trans (max_le ?_ ((vary_bound F.nd F.na _).trans
    (mul_le_mul_of_nonneg_left ((stiff_up F.nh _).trans hy) W.pos.le)))
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [W.large])


lemma on_cycles (h : F.Morph Q X.atPoint) (hs : W.Separated) (hc : F.Check X W z)
    (hn : ∀ a, ‖X.op a‖ ≤ 1) (hz : z ≠ 0)
    (hi : ∀ y, F.edge W y ∈ Z) (ht : ∀ x ∈ Z, L.lap X x ∈ Z)
    (he : ∀ x ∈ Z, F.edge W x = 0 ∧ F.Free (readout W x))
    {x : Sp p (cross W.w w)} (hx : x ∈ Z) (hr : Root (L.lap X) z x) :
    ∃ y, Root (L.lap X) z y ∧ F.edge W y = x := by
  obtain ⟨P,ε,hε,hz',hg,hp⟩ := hc.limit
  have hr' := resolved_nuclear (L.nuclear X) hz
  have hw : ‖L.lap X‖ ≤ 2 := by
    simpa only [mul_one] using wind_bound L X zero_le_one hn hc.powers
  have hm (y) : F.edge W (L.lap X y) = L.lap X (F.edge W y) :=
    DFunLike.congr_fun (h.chain L).symm y
  refine exact_tiny (D:=(F.edge W).toLinearMap) hr' hr' hm hi ht (Real.sqrt_nonneg _) hz' ?_ hx hr
  intro u hu
  obtain ⟨h0,h1⟩ := he _ (ht _ hu)
  obtain ⟨b,hb,hb'⟩ := F.small_approx hg h0 h1
  refine ⟨L.lap X b,?_⟩
  change ‖((L.lap X)^2) u - F.edge W (L.lap X b)‖ ≤ _
  rw [sq,mul_apply_eq_comp,hm,← map_sub]
  refine (L.smooth_lap X hs hn hc.powers hb).trans ?_
  rw [← Real.sqrt_sq (norm_nonneg u),← Real.sqrt_mul (by positivity : 0 ≤ 32*ε)]
  apply Real.sqrt_le_sqrt
  have h₃ : max ‖L.lap X u - up W P (L.lap X u)‖ (ε*‖L.lap X u‖) ≤ 2*ε*‖u‖ := by
    apply max_le (thin_norm (X:=X) L hε hp hc.powers u)
    rw [mul_comm (2:ℝ) ε,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hw _) hε
  have h₄ : ‖L.lap X u - F.edge W b‖ ≤ 2 * (2 * (2 * ‖u‖)) := by
    exact hb'.trans (mul_le_mul hc.small
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_of_opNorm_le _ hw _) (by norm_num))
      (by positivity) (by norm_num))
  calc
    _ ≤ 2 * ε * ‖u‖ * (2 * (2 * (2 * (2 * ‖u‖)))) :=
      mul_le_mul h₃ (mul_le_mul_of_nonneg_left h₄ (by norm_num)) (by positivity) (by positivity)
    _ = _ := by ring
end Frame
end Interior
end GammaProg
end
end

/- Conditions -/
section
noncomputable section
open Finset GammaDwork GpFruit.Nuclear Filter
open scoped Classical Topology
namespace GammaProg.Interior
open Poles Joint Splice
variable {p Q : ℕ} [Fact p.Prime] {B I J : Type} {w : I → PosReal} {v : J → PosReal}

open GpFruit.Nuclear.Block




open Word
namespace Frame
variable {W : Window p B} {F : Frame p w} {E : Frame p v}
  {A C : Type} [Fintype A] [Fintype C] {X : Family p w A} {Y : Family p v C}

variable {κ z : ℂ_[p]} {u : Sp p (cross W.w w)}

lemma ge (F : Frame p w) (W : Window p B) (x : Sp p (cross W.w w)) :
    up W F.G (F.edge W x) = -F.edge W (up W F.G x) := by
  suffices (up W F.G).comp (F.edge W) = -((F.edge W).comp (up W F.G)) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,
    F.gd,F.ga,qn,neg_apply]
  abel

lemma re (F : Frame p w) (W : Window p B) (x : Sp p (cross W.w w)) :
    up W F.R (F.edge W x) = F.edge W (up W F.R x) := by
  suffices (up W F.R).comp (F.edge W) = (F.edge W).comp (up W F.R) from
    DFunLike.congr_fun this x
  apply by_pairs
  intro f y
  simp only [edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,F.rd,F.ra]

lemma axis_edge (F : Frame p w) (W : Window p B) (κ : ℂ_[p]) (x : Sp p (cross W.w w)) :
    F.axis W κ (F.edge W x) = F.edge W (F.axis W κ x) := by
  let M := joint W.H (Family.offset F.Y κ)
  have he : M.comp (F.edge W) = (F.edge W).comp M := by
    apply by_pairs
    intro f y
    have hh : W.H (W.shift f) = W.shift (W.H f) + W.shift f := DFunLike.congr_fun W.HS f
    have hd (a : Sp p w) :
        Family.offset F.Y κ (F.D a) = F.D (Family.offset F.Y κ a) := by
      simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.yd,map_sub,map_smul]
    have ha (a : Sp p w) :
        Family.offset F.Y κ (F.A a) = F.A (Family.offset F.Y κ a) - F.A a := by
      simp only [Family.offset,sub_apply,smul_apply,one_apply_eq_self,F.ya,map_sub,map_smul]
      abel
    simp only [M,edge,vary,ContinuousLinearMap.comp_apply,sub_apply,map_sub,up_pair,lin_pair,
      joint_apply,hd,ha,hh,pa,qs,map_add]
    abel
  change up W F.R (M (F.edge W x)) = F.edge W (up W F.R (M x))
  rw [← F.re]
  exact congrArg (up W F.R) (DFunLike.congr_fun he x)

def dark (F : Frame p w) (W : Window p B) : Submodule ℂ_[p] (Sp p (cross W.w w)) :=
  (F.edge W).toLinearMap.ker ⊓
    (F.edge W).toLinearMap.range.comap (1 + up W F.G).toLinearMap

def quiet (F : Frame p w) (W : Window p B) (κ : ℂ_[p]) : Submodule ℂ_[p] (Sp p (cross W.w w)) :=
  (F.edge W).toLinearMap.ker ⊓
    (F.edge W).toLinearMap.range.comap (1 - up W F.R).toLinearMap ⊓
    (F.edge W).toLinearMap.range.comap (F.axis W κ).toLinearMap

lemma dark_iff : u ∈ F.dark W ↔ F.edge W u = 0 ∧ ∃ a, F.edge W a = u + up W F.G u := Iff.rfl

lemma quiet_iff : u ∈ F.quiet W κ ↔ (F.edge W u = 0 ∧ ∃ a, F.edge W a = u - up W F.R u) ∧
    ∃ b, F.edge W b = F.axis W κ u := Iff.rfl

lemma dark_free (hu : u ∈ F.dark W) : F.Free (readout W u) := by
  obtain ⟨_,a,ha⟩ := dark_iff.mp hu
  let t : Test F.D F.A (readout W u) :=
    { L := fun _ => 1+F.G
      M := fun _ => 1-F.G
      b := readout W a
      base := fun _ _ => by simp only [add_apply,one_apply_eq_self,F.gd,map_sub,sub_eq_add_neg,neg_apply,map_add,map_neg]
      step := fun _ _ => by simp only [add_apply,one_apply_eq_self,F.ga,map_sub,sub_eq_add_neg,neg_apply,map_add,map_neg]
      start := by
        rw [add_apply,one_apply_eq_self,← read_up,← begin_at,← edge,ha]
        simp only [readout,map_add]
      next := fun n => by
        rw [add_apply,one_apply_eq_self,← read_up,← continue_at,← edge,ha]
        simp only [readout,map_add] }
  intro n y _ hy
  obtain ⟨v,hv,_⟩ := hy t
  change F.D v = y + F.G y at hv
  have hh := congrArg F.P hv
  rw [F.pd,map_add,F.pg,← two_smul ℂ_[p] (F.P y)] at hh
  exact (smul_eq_zero.mp hh.symm).resolve_left (by norm_num)

lemma quiet_free (hu : u ∈ F.quiet W κ) (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n)) :
    F.Free (readout W u) := by
  obtain ⟨⟨_,a,hx⟩,b,hb⟩ := quiet_iff.mp hu
  let t : Test F.D F.A (readout W u) :=
    { L := fun _ => 1-F.R
      M := fun _ => 1-F.R
      b := readout W a
      base := fun _ _ => by simp only [sub_apply,one_apply_eq_self,F.rd,map_sub]
      step := fun _ _ => by simp only [sub_apply,one_apply_eq_self,F.ra,map_sub]
      start := by
        rw [sub_apply,one_apply_eq_self,← read_up,← begin_at,← edge,hx]
        simp only [readout,map_sub]
      next := fun n => by
        rw [sub_apply,one_apply_eq_self,← read_up,← continue_at,← edge,hx]
        simp only [readout,map_sub] }
  let s : Test F.D F.A (readout W u) :=
    ⟨F.rate κ,F.rate κ,readout W b,F.rate_D κ,F.rate_A κ,
     by rw [← axis_read,← hb,edge,begin_at],
     fun n => by rw [← axis_read,← hb,edge,continue_at]⟩
  intro n y he hy
  obtain ⟨v,hv,_⟩ := hy t
  change F.D v = y - F.R y at hv
  have hh := congrArg F.P hv
  rw [F.pd,map_sub] at hh
  have hr := (sub_eq_zero.mp hh.symm).symm
  obtain ⟨w',hz,_⟩ := hy s
  change F.D w' = F.rate κ n y at hz
  have hq := congrArg F.P hz
  rw [F.pd,rate_apply,map_sub,map_smul,hr] at hq
  by_contra hy'
  exact ha n (F.eigen he hr (sub_eq_zero.mp hq.symm) hy')

variable (L : W.Loop Q) [Fintype B]

lemma edge_send (h : F.Morph Q X.atPoint) (x : Sp p (cross W.w w)) :
    F.edge W (L.lap X x) = L.lap X (F.edge W x) := DFunLike.congr_fun (h.chain L).symm x

lemma dark_closed (h : F.Morph Q X.atPoint) (x : Sp p (cross W.w w)) (hx : x ∈ F.dark W) :
    L.lap X x ∈ F.dark W := by
  obtain ⟨he,a,ha⟩ := dark_iff.mp hx
  apply dark_iff.mpr
  refine ⟨by rw [edge_send L h,he,map_zero],L.lap X a,?_⟩
  rw [edge_send L h,ha,map_add]
  exact congrArg (L.lap X x + ·) (DFunLike.congr_fun (h.commG L) x)

lemma quiet_closed (h : F.Morph Q X.atPoint) (hk : X.Covariant Q (Family.offset F.Y κ))
    (x : Sp p (cross W.w w)) (hx : x ∈ F.quiet W κ) : L.lap X x ∈ F.quiet W κ := by
  obtain ⟨⟨he,a,ha⟩,b,hb⟩ := quiet_iff.mp hx
  apply quiet_iff.mpr
  refine ⟨⟨by rw [edge_send L h,he,map_zero],L.lap X a,?_⟩,(Q:ℂ_[p])⁻¹ • L.lap X b,?_⟩
  · rw [edge_send L h,ha,map_sub]
    exact congrArg (L.lap X x - ·) (DFunLike.congr_fun (h.commR L) x)
  have hq : (Q:ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.zero_lt_of_lt L.big).ne'
  have hm : L.lap X (F.axis W κ x) = (Q:ℂ_[p]) • F.axis W κ (L.lap X x) :=
    DFunLike.congr_fun (h.commH L hk) x
  rw [map_smul,edge_send L h,hb,hm,inv_smul_smul₀ hq]

theorem dark_exact (h : F.Morph Q X.atPoint) (hs : W.Separated) (hc : F.Check X W z)
    (hn : ∀ a, ‖X.op a‖ ≤ 1) (hz : z ≠ 0) (hx : F.edge W u = 0)
    (hg : up W F.G u = -u) (hr : Root (L.lap X) z u) :
    ∃ y, Root (L.lap X) z y ∧ F.edge W y = u := by
  refine on_cycles L h hs hc hn hz ?_ (dark_closed L h)
    (fun x hx => ⟨(dark_iff.mp hx).1,dark_free hx⟩) (dark_iff.mpr
      ⟨hx,0,by rw [map_zero,hg,add_neg_cancel]⟩) hr
  exact fun y => dark_iff.mpr ⟨F.boundary_square W y,y-up W F.G y,
    by rw [map_sub,F.ge,sub_eq_add_neg]⟩

theorem quiet_exact (h : F.Morph Q X.atPoint) (hs : W.Separated) (hc : F.Check X W z)
    (hk : X.Covariant Q (Family.offset F.Y κ)) (hz : z ≠ 0)
    (ha : ∀ n : ℕ, ¬ F.action.HasEigenvalue (κ - n))
    (hx : F.edge W u = 0) (hp : up W F.R u = u) (hr : Root (L.lap X) z u)
    (hb : ∃ b, F.edge W b = F.axis W κ u) :
    ∃ y, Root (L.lap X) z y ∧ F.edge W y = u := by
  refine on_cycles L h hs hc hk.short hz ?_ (quiet_closed L h hk)
    (fun x hx => ⟨(quiet_iff.mp hx).1.1,quiet_free hx ha⟩)
    (quiet_iff.mpr ⟨⟨hx,0,by rw [map_zero,hp,sub_self]⟩,hb⟩) hr
  exact fun y => quiet_iff.mpr ⟨⟨F.boundary_square W y,y-up W F.R y,
    by rw [map_sub,F.re]⟩,F.axis W κ y,(F.axis_edge W κ y).symm⟩
end Frame
end Interior
end GammaProg
end
end
