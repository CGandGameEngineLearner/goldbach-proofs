import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Power

/- Modified from openai/math, BSD/RADCOM/C03/Loc/Reduction.lean.
   Copyright OpenAI contributors. Apache License 2.0.
   Revision 25d68c071b4859f800ddbe07a3d51f37830104d2.
   The strict comparison is only needed here on objects already killed. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC03.HeckeWeil.AR Sheet.Map.Total
namespace EvalReduction.Core
variable {W : Coh} {v : W.Place} {s t : ℝ} {A B X : W.C.Ob} {f : W.C.Arr}

theorem step_le (v : W.Place) (s : ℝ) : (stepOne v s).im ≤ (1 : W.C.Ob).full :=
  (stepOne v s).im_le_full.trans (congrArg Ob.full (step_on v s).tgt).le

theorem step_mono (v : W.Place) (hs : 0 ≤ s) : (stepOne v s).Mono := by
  apply (W.bundle_iff (v.line (-s))).mp (v.isLine _).bundle
  · exact (stepOne v s).ker_le_full.trans (congrArg Ob.full (step_on v s).src).le
  rw [W.η.cut_ker _ (all _) (all _),step_eta v hs,← Tensor.id_one,Ob.ker_id]

theorem tape_on (v : W.Place) (s : ℝ) : (v.tapeProj s).On 1 (v.tape s) := Ob.proj_on ..

theorem tape_epi (v : W.Place) (s : ℝ) : (v.tapeProj s).Epi := Ob.epi_proj ..

theorem tape_seq (v : W.Place) (hs : 0 ≤ s) : ShortExact (stepOne v s) (v.tapeProj s) :=
  ⟨⟨(step_on v s).tgt.trans (tape_on v s).src.symm,(Ob.ker_proj (step_le v s)).symm⟩,
    step_mono v hs,tape_epi v s⟩

theorem reduce_on (v : W.Place) (s : ℝ) (X : W.C.Ob) : (v.reduce s X).On X (v.red s X) := by
  have h := pair_on (tape_on v s) (Arr.on_self X.id)
  rw [Ob.src_id,Ob.tgt_id,one_mul] at h
  exact h

theorem reduce_epi (v : W.Place) (s : ℝ) (X : W.C.Ob) : (v.reduce s X).Epi :=
  tensor_epi (tape_epi v s) X.epi_id

theorem reduce_ker (v : W.Place) (s : ℝ) (X : W.C.Ob) : (v.reduce s X).ker = v.power s X := by
  rw [Coh.Place.reduce,ker_tensor_r (tape_epi v s),power_formula,
    show (v.tapeProj s).ker = (stepOne v s).im from Ob.ker_proj (step_le v s)]

theorem reduction (v : W.Place) (s : ℝ) (X : W.C.Ob) : SES (tail v s X) X (v.red s X) := by
  have h := epi_seq (reduce_on v s X) (reduce_epi v s X)
  rwa [reduce_ker] at h

theorem rank_line (v : W.Place) (s : ℝ) : W.r (v.line s) = 1 := by
  rw [Coh.r,(v.isLine s).eta,Ob.rk,Rectangle.full_one,ProductLength.len_one]

theorem localR (h : v.Local X) (A : W.C.Ob) : v.Local (X*A) := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_right k A⟩

theorem localL (h : v.Local X) (A : W.C.Ob) : v.Local (A*X) := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_left k A⟩

theorem local_mono (a : f.On A B) (m : f.Mono) (h : v.Local B) : v.Local A := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_mono a m k⟩

theorem local_epi (a : f.On A B) (e : f.Epi) (h : v.Local A) : v.Local B := by
  obtain ⟨s,k⟩ := h
  exact ⟨s,killed_epi a e k⟩

variable [W.Strict]
theorem eta_zero (h : v.Local X) : W.η.ob X = 0 :=
  StrictZero.eq_zero _ (ClosureP02DomChargeSpecAux.cut_eq_bot_of_len (local_tor h))

theorem bundle_tor_zero (h : v.Local X) (b : W.Bundle X) : X = 0 := by
  apply StrictZero.eq_zero
  apply (W.bundle_iff X).mp b le_rfl
  rw [W.η.cut_full (all _),eta_zero h,Ob.full_zero]

theorem roof_tape (v : W.Place) (hs : 0 < s) : W.roof (v.tape s) = v.tapeProj s := by
  have nb : ¬ W.Bundle (v.tape s) := by
    intro b
    have q := bundle_tor_zero (killedLocal (killed_tape v hs.le)) b
    have d : W.d (v.tape s) = v.weight*s := ClosureP02DomChargeSpecAux.tape_d v hs.le
    rw [q,Coh.d,Ob.full_zero,W.charge.zero] at d
    exact (mul_pos v.pos hs).ne d
  have e := Coh.Strict.roof_quot (W := W) (step_le v s) nb
  rw [Coh.Strict.roof_id W.bundle_one, Arr.comp_id (Ob.src_proj ..)] at e
  exact e

theorem tor_iso_eta (a : f.On A B) (ha : v.Local A) (hb : v.Local B) :
    W.η.arr f = (W.η.ob f.src).id := by
  have s : (W.η.arr f).src = 0 := by rw [W.η.src_arr,a.src,eta_zero ha]
  have t : (W.η.arr f).tgt = 0 := by rw [W.η.tgt_arr,a.tgt,eta_zero hb]
  rw [a.src,eta_zero ha]
  apply Arr.ext_mem (show (W.η.arr f).Par (0 : W.G.Ob).id from ⟨s,t⟩)
  intro x hx
  rw [s,Ob.full_zero,Cut.mem_bot] at hx
  rw [hx,map_zero,map_zero]

theorem reduce_id (k : v.Killed s X) : v.reduce s X = X.id := by
  have a := reduce_on v s X
  have i : (v.reduce s X).Iso := ⟨(reduce_ker v s X).trans k.power,reduce_epi v s X⟩
  suffices v.reduce s X = (v.reduce s X).src.id by rwa [a.src] at this
  apply Coh.Strict.compare (W := W) i (tor_iso_eta a (killedLocal k) (killedLocal (killed_red v k.nonneg X)))
  rw [a.src,a.tgt]
  intro nb
  have pos : 0 < s := k.nonneg.lt_of_ne (by
    intro e
    subst s
    have z := (killed_zero v X).mp k
    apply nb
    rw [z,W.bundle_iff,Ob.full_zero]
    exact fun _ u _ => bot_unique u)
  have b : ¬ W.Bundle (v.red s X) := by
    intro b
    have z := bundle_tor_zero (killedLocal (killed_red v k.nonneg X)) b
    have h := i.1
    have eq := i.2
    unfold Arr.Epi at eq
    rw [a.tgt,z,Ob.full_zero] at eq
    have u := (Arr.map_eq_bot_iff (f := v.reduce s X) le_rfl).mp eq
    have y : X.full = ⊥ := by rw [← a.src];exact bot_unique (u.trans h.le)
    exact nb ((W.bundle_iff X).mpr fun _ l _ => bot_unique (l.trans y.le))
  have e := Coh.Strict.roof_mul (W := W) (A := v.tape s) (B := X) b
  have t : W.roof (v.red s X) = W.roof (v.tape s) * W.roof X := e
  change (v.reduce s X).comp (W.roof X) = W.roof (v.red s X)
  rw [t,roof_tape v pos,tensor_factor (v.tapeProj s) (W.roof X),
    show (W.roof X).tgt = X from Coh.Strict.roof_tgt X,
    (tape_on v s).src,Tensor.id_one,one_mul]
  rfl

theorem red_eq (k : v.Killed s X) : v.red s X = X := by
  rw [← (reduce_on v s X).tgt,reduce_id k,Ob.tgt_id]

end EvalReduction.Core
