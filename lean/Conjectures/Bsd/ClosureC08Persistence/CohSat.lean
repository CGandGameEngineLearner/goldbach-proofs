import Conjectures.Bsd.ClosureC08Persistence.CohLoc

/-!
Minimal saturation, regularity, supermodularity, CRT, and cut-defect sum bound
for `Conjectures.Bsd.ClosureC08Persistence`.
Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
C03/Coh/{Basic,Saturation,Rational}.lean, C03/Loc/{Coprime,Spec/Basic}.lean,
C03/Loc/Loss/{Basic,CRT,Defect,Generic,Sum}.lean.
-/

noncomputable section

namespace Conjectures.Bsd.ClosureC08PersistenceAux

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet Conjectures.Bsd.SeedC03.HeckeWeil.AR

/-! ### Charge helpers -/

section ChargeHelpers
variable {C : Sheet} (q : C.Charge)

lemma charge_gap_eq_sup (U V : C.Cut) : q.gap U V = q (U ⊔ V) - q V := by
  have h := q.val U V
  unfold Charge.gap; linarith

lemma charge_map_eq_gap (f : C.Arr) {U : C.Cut} (hu : U ≤ f.src.full) :
    q (f.map U) = q.gap U f.ker := by
  have h := q.map f hu
  unfold Charge.gap; linarith

lemma charge_eq_of_tor_le {W : Coh} {A : W.C.Ob} {U V : W.C.Cut}
    (hv : V ≤ A.full) (huv : U ≤ V) (he : W.η.cut U = W.η.cut V) :
    W.charge U ≤ W.charge V := by
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  · exact (charge_lt hlt hv he).le

lemma charge_strict_mono_lt' {W : Coh} {A : W.C.Ob} {U V : W.C.Cut}
    (t : W.Tor A) (hv : V ≤ A.full) (hlt : U < V) : W.charge U < W.charge V :=
  charge_strict_mono_lt (tor_strict t) hv hlt

lemma charge_strict_mono_le' {W : Coh} {A : W.C.Ob} {U V : W.C.Cut}
    (t : W.Tor A) (hv : V ≤ A.full) (hle : U ≤ V) : W.charge U ≤ W.charge V :=
  charge_strict_mono_le (tor_strict t) hv hle

end ChargeHelpers

/-! ### Saturation and regularity -/

section SatReg
variable {W : Coh} {A B : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut}

lemma cut_infT {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] {O : C.Ob}
    {U V : C.Cut} (hu : U ≤ O.full) (hv : V ≤ O.full) :
    F.cut (U ⊓ V) = F.cut U ⊓ F.cut V :=
  Map.PP.inf (F := F) U V (Map.Total.all O) hu hv

lemma cut_le_fullT {C D : Sheet} (F : C.Map D) [F.Total] [F.PP] {O : C.Ob}
    {U : C.Cut} (hu : U ≤ O.full) : F.cut U ≤ (F.ob O).full :=
  (cut_mono F hu).trans_eq (cut_fullT F O)

lemma bundle_le_ker {f : W.C.Arr} (hb : W.Bundle B) (ht : f.tgt = B)
    (hu : U ≤ f.src.full) (he : W.η.cut U ≤ (W.η.arr f).ker) : U ≤ f.ker := by
  have hm : f.map U = ⊥ :=
    (W.bundle_iff B).mp hb (ht ▸ f.map_le_full U) <| by
      rw [cut_mapT W.η hu]
      apply le_bot_iff.mp
      exact ((W.η.arr f).map_mono he).trans (by rw [Arr.map_ker])
  exact (Arr.map_eq_bot_iff hu).mp hm

lemma sat_le_iff (h : W.Saturated A V) (hu : U ≤ A.full) :
    U ≤ V ↔ W.η.cut U ≤ W.η.cut V := by
  constructor
  · exact cut_mono W.η
  · intro he
    have hbl := bundle_le_ker (U := U) (f := A.proj V) h.bundle (Ob.tgt_proj A V)
      (by rw [Ob.src_proj]; exact hu)
      (by rw [← cut_kerT W.η, Ob.ker_proj h.le]; exact he)
    rwa [Ob.ker_proj h.le] at hbl

lemma sat_eq_of_sat (h : W.Saturated A U) (h' : W.Saturated A V)
    (he : W.η.cut U = W.η.cut V) : U = V :=
  le_antisymm ((sat_le_iff h' h.le).mpr he.le) ((sat_le_iff h h'.le).mpr he.ge)

lemma exists_saturated_cut (hu : U ≤ A.full) :
    ∃ V, W.Saturated A V ∧ W.η.cut V = W.η.cut U := by
  obtain ⟨T, hT, hTe, hTb⟩ := W.exists_torsion (A.quot U)
  have ht' : T ≤ (A.proj U).tgt.full := by rw [Ob.tgt_proj]; exact hT
  have hVle : (A.proj U).comap T ≤ A.full :=
    (Arr.comap_le_full _ _).trans_eq (congrArg Ob.full (Ob.src_proj A U))
  refine ⟨(A.proj U).comap T, ⟨hVle, ?_⟩, ?_⟩
  · let q := Arr.comp ((A.quot U).proj T) (A.proj U)
    have hmid : (A.proj U).tgt = ((A.quot U).proj T).src :=
      (Ob.tgt_proj A U).trans (Ob.src_proj (A.quot U) T).symm
    have hqk : q.ker = (A.proj U).comap T := by
      apply le_antisymm
      · intro x hx
        have hx' := Arr.mem_ker.mp hx
        have hs : x ∈ (A.proj U).src.full := by simpa [q, Arr.src_comp] using hx'.1
        have hfx : (A.proj U) x ∈ ((A.quot U).proj T).ker :=
          Arr.mem_ker.mpr ⟨by rw [← hmid]; exact (A.proj U).apply_mem x,
            by simpa [q, Arr.comp_apply] using hx'.2⟩
        rw [Ob.ker_proj hT] at hfx
        exact ⟨hs, hfx⟩
      · intro x hx
        have hx' := Arr.mem_comap.mp hx
        have hfx : (A.proj U) x ∈ ((A.quot U).proj T).ker := (Ob.ker_proj hT).symm ▸ hx'.2
        exact Arr.mem_ker.mpr ⟨by simpa [q, Arr.src_comp] using hx'.1, by
          simpa [q, Arr.comp_apply] using (Arr.mem_ker.mp hfx).2⟩
    have hkeq : (A.proj ((A.proj U).comap T)).ker = q.ker :=
      (Ob.ker_proj hVle).trans hqk.symm
    obtain ⟨r, hro, _, hri⟩ := outOf_exists (p := q) (q := A.proj ((A.proj U).comap T))
      (Ob.epi_proj A _) (by change q.src = (A.proj _).src; rw [Arr.src_comp, Ob.src_proj, Ob.src_proj])
      hkeq.le
    have hqe : q.Epi := epi_comp (Ob.epi_proj (A.quot U) T) (Ob.epi_proj A U) hmid
    have hri' : r.Iso := (hri hqe) hkeq
    exact (bundle_iso_iff hro hri').mpr hTb
  · apply le_antisymm
    · rw [cut_comapT W.η ht', hTe, Arr.comap_bot, ← cut_kerT W.η, Ob.ker_proj hu]
    · apply cut_mono W.η
      calc U = (A.proj U).ker := (Ob.ker_proj hu).symm
        _ ≤ (A.proj U).comap T := Arr.ker_le_comap _ _

lemma sat_spec_of_reg (h : W.Reg A X) : W.Saturated A (W.sat A X) ∧ W.η.cut (W.sat A X) = X := by
  obtain ⟨U, hu, hUe⟩ := h.lift
  obtain ⟨V, hVs, hVe⟩ := exists_saturated_cut hu
  exact Classical.epsilon_spec (p := fun V => W.Saturated A V ∧ W.η.cut V = X)
    ⟨V, hVs, hVe.trans hUe⟩

lemma reg_saturated (h : W.Reg A X) : W.Saturated A (W.sat A X) := (sat_spec_of_reg h).1
lemma reg_sat_le (h : W.Reg A X) : W.sat A X ≤ A.full := (reg_saturated h).le
lemma reg_eta_sat (h : W.Reg A X) : W.η.cut (W.sat A X) = X := (sat_spec_of_reg h).2

lemma sat_eq_of_reg (h : W.Reg A X) (hV : W.Saturated A V) (he : W.η.cut V = X) :
    V = W.sat A X :=
  sat_eq_of_sat hV (reg_saturated h) (he.trans (reg_eta_sat h).symm)

lemma bundle_reg_of_eq (ha : W.Bundle A) (hu : U ≤ A.full) (he : W.η.cut U = X) :
    W.Reg A X :=
  ⟨⟨ha, he ▸ cut_le_fullT W.η hu⟩, U, hu, he⟩

lemma bundle_reg_bot (ha : W.Bundle A) : W.Reg A ⊥ :=
  bundle_reg_of_eq ha bot_le (Map.PP.bot (F := W.η))

lemma bundle_reg_full (ha : W.Bundle A) : W.Reg A (W.η.ob A).full :=
  bundle_reg_of_eq ha le_rfl (cut_fullT W.η A)

lemma reg_inf (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊓ Y) :=
  bundle_reg_of_eq h.bundle (inf_le_left.trans (reg_sat_le h))
    (by rw [cut_infT W.η (reg_sat_le h) (reg_sat_le k), reg_eta_sat h, reg_eta_sat k])

lemma reg_sup (h : W.Reg A X) (k : W.Reg A Y) : W.Reg A (X ⊔ Y) :=
  bundle_reg_of_eq h.bundle (sup_le (reg_sat_le h) (reg_sat_le k))
    (by rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k])

lemma reg_sat_inf (h : W.Reg A X) (k : W.Reg A Y) :
    W.sat A (X ⊓ Y) = W.sat A X ⊓ W.sat A Y := by
  have hs : W.Saturated A (W.sat A X ⊓ W.sat A Y) := by
    refine ⟨inf_le_left.trans (reg_sat_le h), ?_⟩
    let p := (A.proj (W.sat A X)).pair (A.proj (W.sat A Y))
    have hm : p.ker = W.sat A X ⊓ W.sat A Y := by
      have : p.ker = (A.proj (W.sat A X)).ker ⊓ (A.proj (W.sat A Y)).ker := by
        apply le_antisymm
        · intro x hx
          have hx' := Arr.mem_ker.mp hx
          have hp := pair_apply (f := A.proj (W.sat A X)) (g := A.proj (W.sat A Y))
            (by rw [Ob.src_proj, Ob.src_proj]) x
          rw [hx'.2] at hp
          have h0 := (zip_eq_iff (A.proj (W.sat A X)).tgt.full.zero_mem
            (A.proj (W.sat A Y)).tgt.full.zero_mem
            ((A.proj (W.sat A X)).apply_mem x) ((A.proj (W.sat A Y)).apply_mem x)).mp
            (by rw [zip_zero_zero]; exact hp)
          exact ⟨Arr.mem_ker.mpr ⟨hx'.1, h0.1.symm⟩,
            Arr.mem_ker.mpr ⟨by rw [Ob.src_proj, ← Ob.src_proj A (W.sat A X)]; exact hx'.1, h0.2.symm⟩⟩
        · intro x ⟨hx1, hx2⟩
          refine Arr.mem_ker.mpr ⟨hx1.1, ?_⟩
          rw [pair_apply (f := A.proj (W.sat A X)) (g := A.proj (W.sat A Y))
            (by rw [Ob.src_proj, Ob.src_proj]) x,
            (Arr.mem_ker.mp hx1).2, (Arr.mem_ker.mp hx2).2, zip_zero_zero]
      rw [this, Ob.ker_proj (reg_sat_le h), Ob.ker_proj (reg_sat_le k)]
    have hb : W.Bundle ((A.quot (W.sat A X)).plus (A.quot (W.sat A Y))) :=
      bundle_plus (reg_saturated h).bundle (reg_saturated k).bundle
    let q := A.proj (W.sat A X ⊓ W.sat A Y)
    have hkeq : q.ker = p.ker := (Ob.ker_proj (inf_le_left.trans (reg_sat_le h))).trans hm.symm
    obtain ⟨r, hro, hrsq, _⟩ := outOf_exists (p := p) (q := q) (Ob.epi_proj A _)
      (by change p.src = q.src; rw [src_pair, Ob.src_proj, Ob.src_proj]) hkeq.le
    have hrm : r.Mono := by
      apply bot_unique
      intro y hy
      have hy' := Arr.mem_ker.mp hy
      have hyim : y ∈ q.im := by rw [Ob.epi_proj A _]; exact hro.src ▸ hy'.1
      obtain ⟨x, hx, hxy⟩ := Arr.mem_im.mp hyim
      have hpx : p x = 0 := by rw [← hrsq, Arr.comp_apply, hxy, hy'.2]
      have hxk : x ∈ q.ker := hkeq.symm ▸ Arr.mem_ker.mpr
        ⟨by change x ∈ (A.proj (W.sat A X)).src.full; rw [Ob.src_proj, ← Ob.src_proj A (W.sat A X ⊓ W.sat A Y)]; exact hx, hpx⟩
      exact mem_cut_bot.mpr (hxy.symm.trans (Arr.mem_ker.mp hxk).2)
    exact bundle_of_mono hb hro hrm
  exact (sat_eq_of_reg (reg_inf h k) hs
    (by rw [cut_infT W.η (reg_sat_le h) (reg_sat_le k), reg_eta_sat h, reg_eta_sat k])).symm

lemma supermod_coh (h : W.Reg A X) (k : W.Reg A Y) :
    W.deg A X + W.deg A Y ≤ W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) := by
  have hv := W.charge.val (W.sat A X) (W.sat A Y)
  have hle : W.sat A X ⊔ W.sat A Y ≤ W.sat A (X ⊔ Y) :=
    (sat_le_iff (reg_saturated (reg_sup h k)) (sup_le (reg_sat_le h) (reg_sat_le k))).mpr
      (by rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k, reg_eta_sat (reg_sup h k)])
  have hc := charge_eq_of_tor_le (reg_sat_le (reg_sup h k)) hle
    (by rw [cut_supT W.η, reg_eta_sat h, reg_eta_sat k, reg_eta_sat (reg_sup h k)])
  unfold Coh.deg
  rw [reg_sat_inf h k]
  linarith

end SatReg

/-! ### Specialization, coprime CRT, and cut-defect sum bound -/

section DefectSum
variable {W : Coh} [W.Strict] {A : W.C.Ob} {U V : W.C.Cut} {X Y : W.G.Cut} {h : ℝ}

lemma spec_full {v : W.Place} (e : v.Extended) (hp : 0 ≤ h) (ha : W.Bundle A) :
    v.spec h A (W.η.ob A).full = (v.red h A).full := by
  have hx : W.Host A (W.η.ob A).full := ⟨ha, le_rfl⟩
  refine by_contra fun hne => ?_
  have hlt := charge_strict_mono_lt' (tor_red v hp A) le_rfl ((e.spec_le hp hx).lt_of_ne hne)
  have heq : W.charge (v.spec h A (W.η.ob A).full) = W.charge (v.red h A).full := by
    rw [e.charge_spec hp hx]
    exact (d_red v hp ha).symm
  exact hlt.ne heq

lemma spec_eq_reduce_reg {v : W.Place} (hp : 0 ≤ h) (a : W.Reg A X) :
    v.spec h A X = (v.reduce h A).map (W.sat A X) := by
  rw [v.spec_reg hp a, map_reduce v h (reg_sat_le a)]
  rfl

lemma power_one_mul (v : W.Place) (h : ℝ) (A : W.C.Ob) :
    v.power h 1 * A.full = v.power h A := by
  have := power_mul v h 1 A
  rw [one_mul] at this
  exact this.symm

lemma mul_le_mul_cut_left' {C : Sheet} [C.Tensor] [C.Rectangle] {U V Z : C.Cut}
    (h : U ≤ V) : U * Z ≤ V * Z :=
  sup_eq_right.mp (by rw [← Rectangle.sup_mul, sup_eq_right.mpr h])

lemma mul_le_mul_cut_right' {C : Sheet} [C.Tensor] [C.Rectangle] {U V Z : C.Cut}
    (h : U ≤ V) : Z * U ≤ Z * V :=
  sup_eq_right.mp (by rw [← Rectangle.mul_sup, sup_eq_right.mpr h])

lemma power_one_mul_le (v : W.Place) (h : ℝ) {U : W.C.Cut} (hu : U ≤ A.full) :
    v.power h 1 * U ≤ U := by
  have hle : v.power h 1 ≤ (1 : W.C.Ob).full := power_le_full v h 1
  calc v.power h 1 * U ≤ (1 : W.C.Ob).full * U := mul_le_mul_cut_left' hle
    _ = U := by rw [full_one, one_mul]

lemma coprime_crt {v w : W.Place} (c : v.Coprime w) {k : ℝ} (p : 0 ≤ h) (q : 0 ≤ k)
    {U : W.C.Cut} (hu : U ≤ A.full) :
    U ⊓ (v.reduce h A).ker ⊔ U ⊓ (w.reduce k A).ker = U := by
  rw [(exact_reduce v h A).eq.symm, (exact_reduce w k A).eq.symm]
  change U ⊓ v.power h A ⊔ U ⊓ w.power k A = U
  rw [← power_one_mul v h A, ← power_one_mul w k A]
  refine le_antisymm (sup_le inf_le_left inf_le_left) ?_
  calc U = (1 : W.C.Ob).full * U := by rw [full_one, one_mul]
    _ = (v.power h 1 ⊔ w.power k 1) * U := by rw [c p q]
    _ = v.power h 1 * U ⊔ w.power k 1 * U := Rectangle.sup_mul _ _ _
    _ ≤ U ⊓ (v.power h 1 * A.full) ⊔ U ⊓ (w.power k 1 * A.full) :=
      sup_le_sup (le_inf (power_one_mul_le v h hu) (mul_le_mul_cut_right' hu))
        (le_inf (power_one_mul_le w k hu) (mul_le_mul_cut_right' hu))

lemma sum_gap_map_le {ι : Type*} (s : Finset ι) (f : ι → W.C.Arr)
    (hf : ∀ i ∈ s, (f i).src = A)
    (crt : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ J, J ≤ A.full →
      (J ⊓ (f i).ker) ⊔ (J ⊓ (f j).ker) = J)
    {K : W.C.Cut} (hX : U ≤ A.full) (hK : K ≤ U)
    (he : W.η.cut K = W.η.cut U)
    (hmap : ∀ i ∈ s, (f i).map K ≤ (f i).map V) :
    ∑ i ∈ s, W.charge.gap ((f i).map U) ((f i).map V) ≤ W.charge U - W.charge K := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [Finset.sum_empty]
    exact sub_nonneg.mpr (charge_eq_of_tor_le hX hK he)
  | @insert i s hi ih =>
    let U' := U ⊓ (f i).comap ((f i).map V)
    have hi1 := Finset.mem_insert_self i s
    have hIU : U ≤ (f i).src.full := (hf i hi1).symm ▸ hX
    have hK' : K ≤ U' := le_inf hK
      ((Arr.map_le_iff_le_comap (hK.trans hIU)).mp (hmap i hi1))
    have h' : U' ≤ U := inf_le_left
    have he' : W.η.cut K = W.η.cut U' :=
      le_antisymm (cut_mono W.η hK') ((cut_mono W.η h').trans he.ge)
    have hsame (j) (hj : j ∈ s) : (f j).map U = (f j).map U' := by
      refine le_antisymm ?_ ((f j).map_mono h')
      have hj1 : j ∈ insert i s := Finset.mem_insert_of_mem hj
      have hker : U ⊓ (f i).ker ≤ U' := inf_le_inf_left _ (Arr.ker_le_comap _ _)
      rw [← crt i hi1 j hj1 (by rintro rfl; exact hi hj) U hX, Arr.map_sup]
      exact sup_le ((f j).map_mono hker)
        (((f j).map_mono inf_le_right).trans (by rw [Arr.map_ker]; exact bot_le))
    have hsum := ih
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk => crt j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
      (h'.trans hX) hK' he' (fun j hj => hmap j (Finset.mem_insert_of_mem hj))
    have hg : W.charge.gap ((f i).map U) ((f i).map V) = W.charge U - W.charge U' := by
      have hcap := W.charge.map (f i) hIU
      have hinf := W.charge.map (f i) (h'.trans hIU)
      have hm : (f i).map U' = (f i).map U ⊓ (f i).map V := by
        rw [Arr.map_inf_comap]
      have hk : U' ⊓ (f i).ker = U ⊓ (f i).ker := by
        dsimp only [U']
        rw [inf_assoc, inf_of_le_right (Arr.ker_le_comap _ _)]
      rw [hm, hk] at hinf
      unfold Charge.gap; linarith
    rw [Finset.sum_insert hi, hg]
    have hcong : ∑ j ∈ s, W.charge.gap ((f j).map U) ((f j).map V) =
        ∑ j ∈ s, W.charge.gap ((f j).map U') ((f j).map V) :=
      Finset.sum_congr rfl fun j hj => by rw [hsame j hj]
    rw [hcong]; linarith

def cohCutDefect (W : Coh) (v : W.Place) (h : ℝ) (f : W.C.Arr) (X Y : W.G.Cut) : ℝ :=
  v.weight * h * gap ((W.η.arr f).map X) Y -
    W.charge.gap ((v.redArr h f).map (v.spec h f.src X)) (v.spec h f.tgt Y)

lemma cohCutDefect_eq (v : W.Place) (h : ℝ) {f : W.C.Arr} {B : W.C.Ob}
    (hf : Arr.On f A B) (X Y : W.G.Cut) :
    cohCutDefect W v h f X Y =
      v.weight * h * gap ((W.η.arr f).map X) Y -
        W.charge.gap ((v.redArr h f).map (v.spec h A X)) (v.spec h B Y) := by
  rw [cohCutDefect, hf.src, hf.tgt]

lemma sum_cohCutDefect_id_le {ι : Type*} (s : Finset ι) (vs : ι → W.Place) (H : ι → ℝ)
    (c : (s : Set ι).Pairwise fun i j => (vs i).Coprime (vs j))
    (ext : ∀ i ∈ s, (vs i).Extended)
    (p : ∀ i ∈ s, 0 ≤ H i) (a : W.Reg A X) (b : W.Reg A Y) :
    ∑ i ∈ s, cohCutDefect W (vs i) (H i) A.id X Y ≤
      W.deg A (X ⊓ Y) + W.deg A (X ⊔ Y) - W.deg A X - W.deg A Y := by
  have rs := reg_sup a b
  have le : W.sat A X ⊔ W.sat A Y ≤ W.sat A (X ⊔ Y) :=
    (sat_le_iff (reg_saturated rs) (sup_le (reg_sat_le a) (reg_sat_le b))).mpr
      (by rw [cut_supT W.η, reg_eta_sat a, reg_eta_sat b, reg_eta_sat rs])
  have hterm (i) (hi : i ∈ s) :
      cohCutDefect W (vs i) (H i) A.id X Y =
        W.charge.gap (((vs i).reduce (H i) A).map (W.sat A (X ⊔ Y)))
          (((vs i).reduce (H i) A).map (W.sat A X ⊔ W.sat A Y)) := by
    have hp := p i hi
    have hspX := spec_eq_reduce_reg (v := vs i) hp a
    have hspY := spec_eq_reduce_reg (v := vs i) hp b
    have hspS := spec_eq_reduce_reg (v := vs i) hp rs
    have hgapX : gap X Y = len (X ⊔ Y) - len Y := by
      have hv := len_val X Y; unfold gap; linarith
    have hmap_le : ((vs i).reduce (H i) A).map (W.sat A X) ≤ ((vs i).red (H i) A).full := by
      rw [← tgt_reduce (vs i) (H i) A]; exact ((vs i).reduce (H i) A).map_le_full _
    rw [cohCutDefect_eq (vs i) (H i) ⟨rfl, rfl⟩, arr_idT W.η, Ob.map_id,
      Ob.src_id, Ob.tgt_id,
      inf_of_le_left a.le, redArr_id, Ob.map_id,
      inf_of_le_left (hspX ▸ hmap_le),
      hgapX, mul_sub, charge_gap_eq_sup,
      ← (ext i hi).charge_spec hp rs.toHost, ← (ext i hi).charge_spec hp b.toHost,
      hspX, hspY, hspS, ← Arr.map_sup, Charge.gap,
      inf_of_le_right (Arr.map_mono _ le)]
    ring
  rw [Finset.sum_congr rfl hterm]
  have hsum := sum_gap_map_le s (fun i => (vs i).reduce (H i) A)
    (fun _ _ => src_reduce _ _ _)
    (fun i hi j hj n J hJ => coprime_crt (c hi hj n) (p i hi) (p j hj) hJ)
    (reg_sat_le rs) le (by rw [cut_supT W.η, reg_eta_sat a, reg_eta_sat b, reg_eta_sat rs])
    (fun _ _ => le_rfl)
  have hval := W.charge.val (W.sat A X) (W.sat A Y)
  unfold Coh.deg
  rw [reg_sat_inf a b]
  linarith

end DefectSum

end Conjectures.Bsd.ClosureC08PersistenceAux
