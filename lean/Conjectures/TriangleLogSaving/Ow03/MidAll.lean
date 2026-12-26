import Conjectures.TriangleLogSaving.Ow03.Mid00
import Conjectures.TriangleLogSaving.Ow03.Mid01
import Conjectures.TriangleLogSaving.Ow03.Mid02
import Conjectures.TriangleLogSaving.Ow03.Mid03
import Conjectures.TriangleLogSaving.Ow03.Mid04
import Conjectures.TriangleLogSaving.Ow03.Mid05
import Conjectures.TriangleLogSaving.Ow03.Mid06
import Conjectures.TriangleLogSaving.Ow03.Mid07
import Conjectures.TriangleLogSaving.Ow03.Mid08
import Conjectures.TriangleLogSaving.Ow03.Mid09
import Conjectures.TriangleLogSaving.Ow03.Mid10
import Conjectures.TriangleLogSaving.Ow03.Mid11
import Conjectures.TriangleLogSaving.Ow03.Mid12
import Conjectures.TriangleLogSaving.Ow03.Mid13
import Conjectures.TriangleLogSaving.Ow03.Mid14
import Conjectures.TriangleLogSaving.Ow03.Mid15
import Conjectures.TriangleLogSaving.Ow03.Mid16
import Conjectures.TriangleLogSaving.Ow03.Mid17
import Conjectures.TriangleLogSaving.Ow03.Mid18
import Conjectures.TriangleLogSaving.Ow03.Mid19
import Conjectures.TriangleLogSaving.Ow03.Mid20
import Conjectures.TriangleLogSaving.Ow03.Mid21
import Conjectures.TriangleLogSaving.Ow03.Mid22
import Conjectures.TriangleLogSaving.Ow03.Mid23

namespace OW03.Mid

set_option maxRecDepth 16384 in
theorem all_pass : plans.all check = true :=
  complete (@merge 0 516 516 (@merge 0 258 258 (@merge 0 129 129 (@merge 0 43 86 part0 (@merge 43 43 43 part1 part2)) (@merge 129 43 86 part3 (@merge 172 43 43 part4 part5))) (@merge 258 129 129 (@merge 258 43 86 part6 (@merge 301 43 43 part7 part8)) (@merge 387 43 86 part9 (@merge 430 43 43 part10 part11)))) (@merge 516 258 258 (@merge 516 129 129 (@merge 516 43 86 part12 (@merge 559 43 43 part13 part14)) (@merge 645 43 86 part15 (@merge 688 43 43 part16 part17))) (@merge 774 129 129 (@merge 774 43 86 part18 (@merge 817 43 43 part19 part20)) (@merge 903 43 86 part21 (@merge 946 43 43 part22 part23)))))

end OW03.Mid
