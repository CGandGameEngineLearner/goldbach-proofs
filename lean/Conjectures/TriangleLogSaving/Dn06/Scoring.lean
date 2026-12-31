import Conjectures.TriangleLogSaving.Dn06.Plan
import Conjectures.TriangleLogSaving.Dn06.Read00
import Conjectures.TriangleLogSaving.Dn06.Read01
import Conjectures.TriangleLogSaving.Dn06.Read02
import Conjectures.TriangleLogSaving.Dn06.Read03
import Conjectures.TriangleLogSaving.Dn06.Read04
import Conjectures.TriangleLogSaving.Dn06.Read05
import Conjectures.TriangleLogSaving.Dn06.Read06
import Conjectures.TriangleLogSaving.Dn06.Read07
import Conjectures.TriangleLogSaving.Dn06.Read08
import Conjectures.TriangleLogSaving.Dn06.Read09
import Conjectures.TriangleLogSaving.Dn06.Read10
import Conjectures.TriangleLogSaving.Dn06.Read11

open Finset DN03
open scoped Classical
noncomputable section
namespace JDN

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma short_unique : ∀ t ∈ shortPlan, C A t = 1 :=
  (list_cover (at236020352.2) (list_cover (at670711586.2) (list_cover (at842554322.2) (list_cover (at1173228692.2) (list_cover (at1231105214.2) (list_cover (at1131035284.2) (list_cover (at1457283362.2) (list_cover (at394053754.2) (list_cover (at472912502.2) (list_cover (at221735704.2) (list_cover (at15988559.2) (list_cover (at585427697.2) (list_cover (at45232051.2) (list_cover (at1503315785.2) (list_cover (at39537226.2) (list_cover (at366875867.2) (list_cover (at307135342.2) (list_cover (at115621789.2) (list_cover (at242537492.2) (list_cover (at309322691.2) (list_cover (at232463087.2) (list_cover (at192248566.2) (list_cover (at143410492.2) (list_cover (at148865097.2) list_nil))))))))))))))))))))))))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 20000000 in
lemma full_reads : ∀ t ∈ fullPlan, reads (selects t) t :=
  (list_cover (at236020352.1) (list_cover (at227091257.1) (list_cover (at269644712.1) (list_cover (at670711586.1) (list_cover (at380187296.1) (list_cover (at438400451.1) (list_cover (at842554322.1) (list_cover (at793432382.1) (list_cover (at797284517.1) (list_cover (at1173228692.1) (list_cover (at1477763657.1) (list_cover (at1269715082.1) (list_cover (at1231105214.1) (list_cover (at1029075869.1) (list_cover (at973985624.1) (list_cover (at1131035284.1) (list_cover (at1095074359.1) (list_cover (at1221891049.1) (list_cover (at1457283362.1) (list_cover (at1473278957.1) (list_cover (at1576773152.1) (list_cover (at394053754.1) (list_cover (at131993306.1) (list_cover (at359419189) (list_cover (at472912502.1) (list_cover (at552917042.1) (list_cover (at511450022.1) (list_cover (at221735704.1) (list_cover (at273705139.1) (list_cover (at17595416.1) (list_cover (at15988559.1) (list_cover (at120410954.1) (list_cover (at21571201.1) (list_cover (at585427697.1) (list_cover (at403548272.1) (list_cover (at389382512.1) (list_cover (at45232051.1) (list_cover (at48038294) (list_cover (at447625966) (list_cover (at1503315785.1) (list_cover (at890345431.1) (list_cover (at1534022311.1) (list_cover (at39537226.1) (list_cover (at81881836.1) (list_cover (at97042679.1) (list_cover (at366875867.1) (list_cover (at391972862.1) (list_cover (at444766757.1) (list_cover (at307135342.1) (list_cover (at302664127.1) (list_cover (at305754067.1) (list_cover (at115621789.1) (list_cover (at351549391.1) (list_cover (at123947974.1) (list_cover (at242537492.1) (list_cover (at242208212.1) (list_cover (at304504292.1) (list_cover (at309322691.1) (list_cover (at900114221.1) (list_cover (at818945441.1) (list_cover (at232463087.1) (list_cover (at175884782.1) (list_cover (at189825317.1) (list_cover (at192248566.1) (list_cover (at889758526.1) (list_cover (at828328066.1) (list_cover (at143410492.1) (list_cover (at196530937.1) (list_cover (at172172092.1) (list_cover (at148865097.1) (list_cover (at146425352.1) (list_cover (at157085757.1) (list_cover (at189249946) (list_cover (at365092921) (list_cover (at974775631) list_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

end JDN
end
