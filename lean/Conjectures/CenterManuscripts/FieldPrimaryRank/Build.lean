import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildTower

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Computable
namespace Build

lemma existsRE {X Y : Type} [Primcodable X] [Primcodable Y] [Inhabited Y]
    {p : X → Y → Bool} (hp : Computable₂ p) : REPred (fun x => ∃ y, p x y = true) := by
  let f (n : ℕ) := (Encodable.decode (α:=Y) n).getD default
  have hf : Computable f := option_getD Computable.decode (const default)
  have h : Partrec (fun x => Nat.rfind (fun n => Part.some (p x (f n)))) :=
    Partrec.rfind (hp.comp fst (hf.comp snd)).partrec
  refine h.dom_re.of_eq (fun x => ?_)
  refine Nat.rfind_dom.trans ?_
  constructor
  · rintro ⟨n,hn,_⟩
    exact ⟨f n,by exact (Part.mem_some_iff.mp hn).symm⟩
  rintro ⟨y,hy⟩
  exact ⟨Encodable.encode y,by simp [f,hy],fun _ => trivial⟩

lemma encodeEqC {Y : Type} [Primcodable Y] :
    Computable₂ (fun a b : Y => Encodable.encode a == Encodable.encode b) :=
  (Primrec.beq.to_comp.comp (Primrec.encode.to_comp.comp fst)
    (Primrec.encode.to_comp.comp snd)).to₂


lemma graphRE {X Y Z : Type} [Primcodable X] [Primcodable Y] [Primcodable Z] [Inhabited Y]
    {p : X → Y → Bool} (hp : Computable₂ p) {g : Y → Z} (hg : Computable g) :
    REPred fun t : X × Z => ∃ y, p t.1 y = true ∧ g y = t.2 := by
  let c (t : X × Z) (y : Y) := p t.1 y && Encodable.encode (g y) == Encodable.encode t.2
  have hc : Computable₂ c := (Primrec.and.to_comp.comp
    (hp.comp (fst.comp fst) snd) (encodeEqC.comp (hg.comp snd) (snd.comp fst))).to₂
  exact (existsRE hc).of_eq (fun t => by simp [c])

def test (T : Ops) (p : Input × ℕ) (v : Data × Large) :=
  small T p.1 p.2 v.1 && large T p.2 v.1 v.2

lemma testC (T : Ops) : Computable₂ (test T) := by
  have t : Computable (fun p : (Input × ℕ) × (Data × Large) => p.1.1) := fst.comp fst
  have m : Computable (fun p : (Input × ℕ) × (Data × Large) => p.1.2) := snd.comp fst
  exact (Primrec.and.to_comp.comp (smallC T t m (fst.comp snd))
    (largeC T m (fst.comp snd) (snd.comp snd))).to₂
end Build

theorem build : BuildSpec := by
  obtain ⟨T⟩ := ops
  refine ⟨_,Build.graphRE (Build.testC T) Build.outputC,?_⟩
  intro K _ _ a l ha b c d e f E hE m hm
  constructor
  · obtain ⟨w,hw,M,hM,μ,hμ⟩ := Build.small_exists T ha b c d e f hm
    obtain ⟨u,hu⟩ := Build.large_exists T hμ hm
    refine ⟨Build.output (w,u),(w,u),?_⟩
    exact ⟨(Bool.and_eq_true _ _).mpr ⟨hw,hu⟩,rfl⟩
  rintro t ⟨⟨w,u⟩,h⟩
  simp only [Build.test,Bool.and_eq_true] at h
  obtain ⟨⟨hw,hu⟩,rfl⟩ := h
  exact Build.sound ha hm hw hu

end
end PRank
