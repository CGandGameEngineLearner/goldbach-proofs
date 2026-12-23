import Mathlib
import Conjectures.Bsd.ClosureP02EvalTheory.Defect

/- Construction of the filtration and layer operations on a strict cohort. -/
noncomputable section
open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
namespace EvalReduction.Core
variable {W : Coh} [W.Strict] {v : W.Place} {L : W.C.Ob → ℝ}
  {A B X Y : W.C.Ob} {f g : W.C.Arr} {s : ℝ}

theorem id_on {C : Sheet} (A : C.Ob) : A.id.On A A := ⟨rfl,rfl⟩

theorem shift_right (h : Ray v L) (hx : v.Local (X*Y)) (t : ℝ) :
    v.Local (X*v.shift t Y) ∧ L (X*v.shift t Y) = L (X*Y) := by
  have a := pair_on (braid_on X (v.line t)) (id_on Y)
  rw [mul_assoc,mul_assoc] at a
  have b := tensor_iso_right (braid_iso X (v.line t)) Y
  have l := local_mono a b.1 (localL hx (v.line t))
  exact ⟨l,(semi_iso h.toSemilength a b l).trans (shift_val h hx t)⟩

theorem semi_sub (h : Semilength v L) {U V : W.C.Cut} (e : U ≤ V) (hx : v.Local X) :
    L (X.sub U) ≤ L (X.sub V) := by
  have q := h.add (proj_seq X V U) (local_mono (X.incl_on V) (X.mono_incl V) hx)
  rw [inf_eq_right.mpr e] at q
  exact (le_add_of_nonneg_right (h.nonneg _)).trans q.le

theorem epi_image (h : Semilength v L) (a : f.On A X) (b : g.On A B) (eg : g.Epi)
    (le : f.ker ≤ g.ker) (ha : v.Local A) : L B ≤ L (X.sub f.im) := by
  have q := h.add (seq_im f) (by rw [a.src];exact ha)
  rw [a.src,a.tgt] at q
  linarith [h.add (epi_seq b eg) ha,semi_sub h le ha]

theorem defect_bound (h : Ray v L) (ses : SES A X B) (hx : v.Killed s X) (Y : W.C.Ob) :
    L (A * tail v s Y) ≤ L (X * Y) - L (B * Y) := by
  obtain ⟨d,hd,ed,comp⟩ := tail_cover v s Y
  obtain ⟨i,p,hi,hp,he⟩ := ses
  have lx := killedLocal hx
  have la := local_mono hi he.mono lx
  have lb := local_epi hp he.epi lx
  let T := v.shift (-s) Y
  have a := epi_image h.toSemilength (pair_on hi (id_on T)) (pair_on (id_on A) hd)
    (tensor_epi A.epi_id ed) (defect_ker hi he.mono hx hd ed comp) (localR la T)
  have b := exact_value h.toSemilength (pair_on hp (id_on T))
    (RightExact.exact T he.toExact he.epi) (RightExact.epi T he.epi) (localR lx T)
  rw [← (shift_right h (localR lx Y) (-s)).2,← (shift_right h (localR lb Y) (-s)).2]
  exact le_sub_iff_add_le.mpr ((add_le_add_left a _).trans b.le)

theorem zero_mul_ob (X : W.C.Ob) : (0 : W.C.Ob)*X = 0 := by
  apply StrictZero.eq_zero
  rw [Rectangle.full_mul,Ob.full_zero,Rectangle.bot_mul]

theorem filtration (v : W.Place) : Filtration v where
  toBasics := basics v
  diamond := SES.diamond
  assoc := SES.assoc
  idSeq := SES.identity
  kRight := by
    rintro A X B s ⟨i,p,hi,hp,e⟩ k
    exact killed_epi hp e.epi k
  kLeft := killed_left
  seqL := by
    rintro A X B Z ⟨i,p,hi,hp,e⟩ b
    exact ⟨_,_,pair_on (id_on Z) hi,pair_on (id_on Z) hp,tensor_seq_l b.flat e⟩
  seqR := by
    rintro A X B Z ⟨i,p,hi,hp,e⟩ b
    exact ⟨_,_,pair_on hi (id_on Z),pair_on hp (id_on Z),tensor_seq_r b.flat e⟩
  subadd := subadd
  factor := by
    intro L X Z M p h hp ep hx
    exact semi_epi h (pair_on (id_on X) hp) (tensor_epi X.epi_id ep) (localR hx M)
  defect := defect_bound
  zeroMul := by
    intro L h Y
    rw [zero_mul_ob,semi_zero h.toSemilength]

theorem layers (v : W.Place) : Layers v where
  toFiltration := filtration v
  reduction := reduction v
  kTail := killed_tail
  kMono := killed_later
  kZero := killed_zero v _
  kRed := killed_red v
  tailZero := by
    intro s
    have q : v.power s 0 = ⊥ := bot_unique ((pow_le v s 0).trans Ob.full_zero.le)
    rw [tail,q,sub_bot]
  sum := local_sum
  add := by
    intro L X Y h hx hy
    exact (h.add ⟨X.inl Y,X.snd Y,⟨rfl,rfl⟩,⟨rfl,rfl⟩,Ob.shortExact_inl_snd⟩ (local_sum hx hy)).symm
  ltMul := by
    intro L X Y h hx s
    obtain ⟨d,hd,ed,_⟩ := tail_cover v s Y
    have a := shift_right h hx (-s)
    exact (semi_epi h.toSemilength (pair_on (id_on X) hd) (tensor_epi X.epi_id ed) a.1).trans a.2.le
  redMul := by
    intro L X Y h hx s
    exact semi_epi h.toSemilength (pair_on (reduce_on v s X) (id_on Y))
      (tensor_epi (reduce_epi v s X) Y.epi_id) hx

theorem of_rectangles (r : ∀ {W : Coh} [W.Strict] (v : W.Place), Rectangles v) :
    Conjectures.Bsd.SeedC04.EvalTheory := by
  refine of_algebra (fun v => layers v) ?_ r
  intro W h v
  letI := layers v
  exact cut_lift v

end EvalReduction.Core
