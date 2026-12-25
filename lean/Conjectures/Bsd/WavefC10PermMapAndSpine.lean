import Conjectures.Bsd.ClosureLowerWaveFV1



theorem Conjectures.Bsd.WavefC10PermMapAndSpine : (Conjectures.Bsd.LowerWaveFV1.C10PermMapAndSpineTheory) := by
  constructor
  · intro svc
    exact @svc.transfer
  · rintro ⟨q,f,w,t,_,rec,ep,var,sites⟩ ⟨slots,gate,assembly,_⟩
    intro W _ G hg a r good opt cost sky calib
    intro _ ε he
    have law := q.law hg r good opt
    have first := f.out _ law
    have lift := w.out _ law (t.wing _ law)
    have recover := rec.out _ law first lift
    have endpoint := ep.out _ law cost
    have v := var.out _ law first recover
    have sit := sites.sites _ sky calib law first endpoint
    apply assembly.request _ law first recover endpoint v sit _ he
    intro root
    obtain ⟨s,e,h,n,k⟩ := slots.provides hg r good opt law cost recover root
    exact ⟨s,e,h,n,k,gate.gateway _ s h⟩
