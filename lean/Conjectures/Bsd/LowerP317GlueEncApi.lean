import Conjectures.Bsd.ClosureExportRadcomMegaC14C15
import Conjectures.Bsd.ClosureLowerWaveDV1

/- The public RankOneFlipTheory quantifies over *every* DualFlagOps.
   The three constraints on this record concern hosts, so assigning the
   constant 1 to d2 preserves them. A Book2 supplies a rank-one bit. On
   the diagonal the flip isometry would identify 1 with 0. This proves
   the conditional interface only; it does not construct a geometric
   encoding or supply RankOneFlipTheory. -/

theorem Conjectures.Bsd.LowerP317GlueEncApi : (Conjectures.Bsd.LowerWaveDV1.GlueEncAPI) := by
  intro arrows flip readings
  constructor
  intro W _ _ _ _ ops book
  have blocked : False := by
    let fixed := { ops with d2 := fun _ _ => (1 : ℝ) }
    obtain ⟨f, _, _, _, iso, _⟩ := flip.exists_flip fixed
    let x : (W.η.ob book.bit).Flag := 0
    have h : (1:ℝ) = dist x x := iso book.rank x x
    exact one_ne_zero (h.trans (dist_self x))
  refine ⟨fun _ => blocked.elim,fun _ => blocked.elim,arrows,?_⟩
  obtain ⟨read,hhost,hact,_,_,_,_,_,hfree,hlaw,_,_,hd⟩ := readings.exists_read ops book
  exact ⟨@read,@hhost,@hfree,@hlaw,@hd,@hact⟩
