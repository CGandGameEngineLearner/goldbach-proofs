import Mathlib
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.Batch
import Conjectures.CenterManuscripts.FieldSelmerOrderAlgorithm.EligibleSpec

namespace SelOrder
noncomputable section
open scoped Classical
open Conjectures.CenterManuscripts PRank PRank.Witness NumberField
open WeierstrassCurve hiding IsIntegral
open FieldSysCommon Computable
open PRank.Build (translate translateC val_curve)
open PRank.Witness.Code (Setup autos autosC keys_total pts_total arrays arraysC words)

private abbrev Ticket := Cert × ℕ × ℕ

private theorem searchCount {g : (Input × ℕ) × Cert → Prop} (hg : REPred g)
    {check : Data × ℕ → Bool} (hcheck : Computable check)
    {count : Data × ℕ → ℕ} (hcount : Computable count) :
    ∃ ord : Number, Partrec ord ∧ ∀ x m,
      (∃ t k, g ((x,4*m),t) ∧ check ((x,m,t),k) = true) →
      ∃ t k, g ((x,4*m),t) ∧ check ((x,m,t),k) = true ∧ count ((x,m,t),k) ∈ ord (x,m) := by
  obtain ⟨r,hr,er⟩ := PRank.Upper.robust hg
  let f (a : Input × ℕ) (z : Ticket) := ((a.1,a.2,z.1),z.2.2)
  let test (a : Input × ℕ) (z : Ticket) :=
    r (((a.1,4*a.2),z.1),z.2.1) && check (f a z)
  have a := fst (α:=Input × ℕ) (β:=Ticket)
  have z := snd (α:=Input × ℕ) (β:=Ticket)
  have cf : Computable₂ f :=
    (((fst.comp a).pair ((snd.comp a).pair (fst.comp z))).pair (snd.comp (snd.comp z))).to₂
  have ct : Computable₂ test := by
    have q := Primrec.nat_mul.to_comp.comp (const 4) (snd.comp a)
    have h := hr.to_comp.comp ((((fst.comp a).pair q).pair (fst.comp z)).pair (fst.comp (snd.comp z)))
    exact (Primrec.and.to_comp.comp h (hcheck.comp (cf.comp fst snd))).to₂
  obtain ⟨s,cs,es⟩ := FieldSysCommon.search ct
  refine ⟨fun a => (s a).map (fun z => count (f a z)),
    cs.map (hcount.comp (cf.comp fst snd)).to₂, ?_⟩
  rintro x m ⟨t,k,ht,hk⟩
  obtain ⟨n,hn⟩ := (er _).mp ht
  have yes : test (x,m) (t,n,k) = true := by
    change (r (((x,4*m),t),n) && check ((x,m,t),k)) = true
    simp [hn,hk]
  obtain ⟨⟨u,b,j⟩,hm,e⟩ := es (x,m) ⟨(t,n,k),yes⟩
  change (r (((x,4*m),u),b) && check ((x,m,u),j)) = true at e
  rw [Bool.and_eq_true] at e
  exact ⟨u,j,(er _).mpr ⟨b,e.1⟩,e.2,Part.mem_map _ hm⟩

private def entries (d : Data) := arrays d.2.2.points (autos d.2.2).length

private lemma entriesC : Computable entries :=
  arraysC.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
    (list_length.comp (autosC.comp (snd.comp snd)))

private def input (z : Data × ℕ) := translate z.1.2.2.h z.1.2.2.a0 z.1.1

private lemma inputC : Computable input := by
  have t := snd.comp (snd.comp (fst (α:=Data) (β:=ℕ)))
  exact translateC (fst.comp t) (fst.comp (snd.comp t)) (fst.comp fst)

private lemma pointsC : Computable (fun z : Data × ℕ => z.1.2.2.points) :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp fst))))

theorem finish (hc : Count.CountSpec) (he : EligibleSpec) : PRank.Orders := by
  obtain ⟨g,hg,gOK⟩ := PRank.build
  obtain ⟨p,hp,pOK⟩ := he
  obtain ⟨ok,hok,check,hcheck,complete,sound⟩ := batch hp entriesC
  obtain ⟨count,hcount,countOK⟩ := hc input (fun z => z.1.2.1) (fun z => autos z.1.2.2)
    (fun z => z.1.2.2.points) ok inputC (fst.comp (snd.comp fst))
    (autosC.comp (snd.comp (snd.comp fst))) pointsC hok
  obtain ⟨ord,ho,ho'⟩ := searchCount hg hcheck hcount
  refine ⟨ord,ho,?_⟩
  intro K _ _ a l ha b c d e f E hE m hm
  let x : Input := (l,b,c,d,e,f)
  obtain ⟨ex,gs⟩ := @gOK K _ _ a l ha b c d e f hE (4*m) (by omega)
  have checkH (t : Cert) (ht : g ((x,4*m),t)) :
      ∃ M H : IntermediateField K (L K), ∃ (_ : NumberField M) (_ : NumberField H)
        (_ : Normal K H) (_ : Normal ℚ H) (β : H), Nonempty (SplitData E (4*m) M H) ∧
          IsIntegral ℤ β ∧ val β t.a0 = algebraMap K H a ∧
          Setup β E (4*m) (translate t.h t.a0 x) (autos t) t.points := by
    obtain ⟨M,H,hM,hH,β,⟨data⟩,hn,hn',hi,hβ,h0,hc,hp⟩ := gs t ht
    exact ⟨M,H,hM,hH,hn,hn',β,⟨data⟩,hi,h0,hβ,val_curve h0 _ _ _ _ _ _,
      keys_total ha hβ h0 hc,pts_total data hp⟩
  have yes : ∃ t k, g ((x,4*m),t) ∧ check ((x,m,t),k) = true := by
    obtain ⟨t,ht⟩ := ex
    obtain ⟨M,H,hM,hH,hn,hn',β,⟨data⟩,hi,h0,h⟩ := checkH t ht
    have hall (w : Code.Word) (hw : w ∈ entries (x,m,t)) :
        ∃ v, p ((x,m,t),w,v) := by
      obtain ⟨u,hu⟩ := (words h).1 w hw
      refine ⟨decide (Count.Eligible E m u),?_⟩
      exact (pOK (E:=E) (x:=x) (t:=t) ha rfl hm data hi h0 h hu _).mpr (by simp)
    obtain ⟨k,hk⟩ := complete _ hall
    exact ⟨t,k,ht,hk⟩
  obtain ⟨t,k,ht,hk,hord⟩ := ho' x m yes
  obtain ⟨M,H,hM,hH,hn,hn',β,⟨data⟩,hi,h0,h⟩ := checkH t ht
  refine ⟨_,hord,(countLaw K E m hm).1, countOK ((x,m,t),k) hm data h ?_⟩
  intro w hw u hu
  exact (pOK (E:=E) (x:=x) (t:=t) ha rfl hm data hi h0 h hu _).mp (sound _ _ hk w hw)

end
end SelOrder

