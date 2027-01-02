import Conjectures.LanglandsBridgesLiu.Assembly.Moving973
namespace LiuGlobalTransfer
set_option maxHeartbeats 90000000
set_option maxRecDepth 50000
set_option synthInstance.maxHeartbeats 600000
theorem innerOfMoving (move : MovingParameter) : InnerParameter := by
  classical
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK
  obtain ⟨_,hok⟩ := Conjectures.LanglandsBridges.V4IntegralInnerTwistTrivialization
    p n r F S w u D h G d V σ τ hn eq gm lm.2.2.2.1 reg op fx
    (fun g => ⟨(equiv g).1,(equiv g).2.1,(equiv g).2.2.2⟩) pinG dc ds dg hv
  obtain ⟨H',K',hH',hK',ht,_⟩ := Conjectures.LanglandsBridges.V4TwistedMatrixAdelicDiscreteness
    p n F S G d V σ eq hv j (fun v => (hj v).1) jint
  have he : H' = H := by
    funext v
    ext x
    rw [hH',hH]
  subst H'
  have ke : K' = K := by
    funext v
    ext x
    rw [hK',hK]
  subst K'
  apply (movingIffCharts.mp move) p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK
  · filter_upwards [hok] with v good
    obtain ⟨a,ha,_⟩ := good.2
    exact ⟨(hj v).2 ⟨a,ha⟩,good.1⟩
  · exact fun v => (ht v).2

theorem movingOfInner (all : InnerParameter) : MovingParameter := by
  classical
  apply movingIffCharts.mpr
  intro p l n r hp hl F k hf halg hff hk hnorm hka hcl ι
    I J X M pair ev T Z coord pin model B Γ P q c geom W
    S w u D h G L d V σ τ E O inc tw sep desc loc act C eqs deg pos fix simple
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K qs hj jint hH hK _ _
  exact all p l n r F k ι S w u D h G L d V σ τ
    hpl hn eq gm lm reg op fx equiv pinL pinG dc ds dg hv j H K hj jint hH hK

theorem jointFromMoving (move : MovingParameter) (target : Published.Target) :
    Published.PSharpTransferV4 ∧ Published.PSharpReciprocityV4 :=
  Published.completeFromTwo (.inr (.inl (innerOfMoving move))) target

#print axioms innerOfMoving
#print axioms movingOfInner
#print axioms jointFromMoving
end LiuGlobalTransfer
