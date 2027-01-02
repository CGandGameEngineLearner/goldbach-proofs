import Conjectures.LanglandsBridgesLiu.Assembly.DirectTransfer
import Conjectures.LanglandsBridgesLiu.Assembly.SharpProjection

namespace LiuGlobalTransfer
theorem directIffBoth :
    DirectTransferV4 ↔ SharpTransferV4 ∧ SharpReciprocityV4 := by
  rw [← directTransferEq]
  exact sharpTransferIffBoth

theorem directReciprocity (h : DirectTransferV4) : SharpReciprocityV4 :=
  (directIffBoth.mp h).2

#print axioms directIffBoth
#print axioms directReciprocity
end LiuGlobalTransfer
