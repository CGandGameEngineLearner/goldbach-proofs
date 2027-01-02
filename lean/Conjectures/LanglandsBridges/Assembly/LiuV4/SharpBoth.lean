import Conjectures.LanglandsBridges.Assembly.LiuV4.SharpReciprocityV4
import Conjectures.LanglandsBridges.Assembly.LiuV4.SharpTransferV4
import Conjectures.LanglandsBridges.Assembly.LiuV4.SourceUntwistRoute
namespace LiuGlobalTransfer
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 25000
-- Current1  L-langlands-bridges-v4-unramified-integral-coordinate-equivalence  0bc728746ac14656fdc6d989aae3df32dae517beea2a4f67dea0a29a76943e74
-- Current3  L-langlands-bridges-v4-automorphic-finite-trace-windows  bee77182d6a02b6d43fa3e215a4764ac20a2efd8b3685223575cb70c1925882e
-- Chevalley  L-langlands-bridges-v4-split-chevalley-matrix-realization  d8f8c4fd39fff474b81aa30b796917369464d9595f983b108a9056a59a0a9dfc
-- RootedTask  L-langlands-bridges-v4-rooted-weil-simultaneous-eigenfunctions  bc86b6642e6a47f1b8dc3b0663fb576b6dc5ecdba6d681d27c64c66c8fb35d22

theorem bothOnDeskInputs (models : Chevalley) (levels : Current1)
    (windows : Current3) (realize : RootedTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  ⟨sharpTransferV4 models levels (traceIff.mpr windows) realize,
   sharpReciprocityV4 models realize⟩

theorem bothByDegreeAndLevi (models : Chevalley) (levels : Current1)
    (lattice : CenterLattice) (finite : FiniteCentralTask) (untwist : UntwistWindows)
    (support : SupportTask) (ell : FiniteEll) (remove : RemoveEll) (lift : InductionTask) :
    SharpTransferV4 ∧ SharpReciprocityV4 :=
  bothOnDeskInputs models levels
    (traceSuffices (tracePair (cuspByDegree lattice finite untwist) support))
    (rootedByLevi (ellipticByPairs ell remove) lift)
#print axioms bothOnDeskInputs
#print axioms bothByDegreeAndLevi
end LiuGlobalTransfer
