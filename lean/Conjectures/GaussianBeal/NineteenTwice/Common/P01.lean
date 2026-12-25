import Conjectures.GaussianBeal.NineteenTwice.Common.P00

namespace NT
open NumberField
open NumberField.Units
namespace Cb

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
def pool : List G := [⟨1,1⟩,⟨1,2⟩,⟨1,4⟩,⟨1,6⟩,⟨1,10⟩,⟨1,14⟩,⟨1,16⟩,⟨1,20⟩,⟨1,24⟩,⟨1,26⟩,⟨1,36⟩,⟨1,40⟩,⟨1,54⟩,⟨1,56⟩,⟨1,66⟩,⟨1,74⟩,⟨1,84⟩,⟨1,90⟩,⟨1,94⟩,⟨1,110⟩,⟨1,116⟩,⟨1,120⟩,⟨1,124⟩,⟨1,126⟩,⟨1,130⟩,⟨2,1⟩,⟨2,3⟩,⟨2,5⟩,⟨2,7⟩,⟨2,13⟩,⟨2,15⟩,⟨2,17⟩,⟨2,27⟩,⟨2,33⟩,⟨2,35⟩,⟨2,37⟩,⟨2,45⟩,⟨2,47⟩,⟨2,57⟩,⟨2,65⟩,⟨2,67⟩,⟨2,73⟩,⟨2,85⟩,⟨2,87⟩,⟨2,95⟩,⟨2,97⟩,⟨2,103⟩,⟨2,115⟩,⟨2,117⟩,⟨2,125⟩,⟨3,0⟩,⟨3,2⟩,⟨3,8⟩,⟨3,10⟩,⟨3,20⟩,⟨3,32⟩,⟨3,38⟩,⟨3,40⟩,⟨3,52⟩,⟨3,58⟩,⟨3,62⟩,⟨3,70⟩,⟨3,82⟩,⟨3,88⟩,⟨3,98⟩,⟨3,100⟩,⟨3,110⟩,⟨3,112⟩,⟨3,118⟩,⟨4,1⟩,⟨4,5⟩,⟨4,9⟩,⟨4,11⟩,⟨4,15⟩,⟨4,21⟩,⟨4,25⟩,⟨4,29⟩,⟨4,31⟩,⟨4,41⟩,⟨4,49⟩,⟨4,51⟩,⟨4,55⟩,⟨4,65⟩,⟨4,75⟩,⟨4,79⟩,⟨4,81⟩,⟨4,89⟩,⟨4,91⟩,⟨4,95⟩,⟨4,99⟩,⟨4,109⟩,⟨4,115⟩,⟨4,119⟩,⟨4,121⟩,⟨4,125⟩,⟨4,129⟩,⟨5,2⟩,⟨5,4⟩,⟨5,6⟩,⟨5,8⟩,⟨5,16⟩,⟨5,18⟩,⟨5,22⟩,⟨5,24⟩,⟨5,26⟩,⟨5,28⟩,⟨5,32⟩,⟨5,34⟩,⟨5,36⟩,⟨5,42⟩,⟨5,46⟩,⟨5,52⟩,⟨5,58⟩,⟨5,68⟩,⟨5,72⟩,⟨5,74⟩,⟨5,76⟩,⟨5,94⟩,⟨5,96⟩,⟨5,98⟩,⟨5,102⟩,⟨5,106⟩,⟨5,108⟩,⟨5,112⟩,⟨5,124⟩,⟨5,126⟩,⟨5,132⟩,⟨6,1⟩,⟨6,5⟩,⟨6,11⟩,⟨6,19⟩,⟨6,25⟩,⟨6,29⟩,⟨6,31⟩,⟨6,49⟩,⟨6,55⟩,⟨6,59⟩,⟨6,65⟩,⟨6,71⟩,⟨6,79⟩,⟨6,91⟩,⟨6,119⟩,⟨6,125⟩,⟨7,0⟩,⟨7,2⟩,⟨7,8⟩,⟨7,10⟩,⟨7,12⟩,⟨7,18⟩,⟨7,20⟩,⟨7,38⟩,⟨7,50⟩,⟨7,52⟩,⟨7,58⟩,⟨7,68⟩,⟨7,72⟩,⟨7,78⟩,⟨7,80⟩,⟨7,88⟩,⟨7,92⟩,⟨7,102⟩,⟨7,110⟩,⟨7,120⟩,⟨7,128⟩,⟨8,3⟩,⟨8,5⟩,⟨8,7⟩,⟨8,13⟩,⟨8,17⟩,⟨8,23⟩,⟨8,33⟩,⟨8,35⟩,⟨8,37⟩,⟨8,43⟩,⟨8,45⟩,⟨8,47⟩,⟨8,55⟩,⟨8,57⟩,⟨8,65⟩,⟨8,73⟩,⟨8,75⟩,⟨8,93⟩,⟨8,97⟩,⟨8,123⟩,⟨8,127⟩,⟨9,4⟩,⟨9,10⟩,⟨9,14⟩,⟨9,16⟩,⟨9,26⟩,⟨9,34⟩,⟨9,44⟩,⟨9,56⟩,⟨9,64⟩,⟨9,74⟩,⟨9,76⟩,⟨9,80⟩,⟨9,86⟩,⟨9,106⟩,⟨9,116⟩,⟨9,130⟩,⟨10,1⟩,⟨10,3⟩,⟨10,7⟩,⟨10,9⟩,⟨10,13⟩,⟨10,17⟩,⟨10,19⟩,⟨10,21⟩,⟨10,27⟩,⟨10,29⟩,⟨10,31⟩,⟨10,39⟩,⟨10,43⟩,⟨10,47⟩,⟨10,53⟩,⟨10,59⟩,⟨10,61⟩,⟨10,69⟩,⟨10,77⟩,⟨10,81⟩,⟨10,87⟩,⟨10,99⟩,⟨10,101⟩,⟨10,103⟩,⟨10,107⟩,⟨10,109⟩,⟨10,111⟩,⟨10,117⟩,⟨10,121⟩,⟨10,127⟩,⟨10,129⟩,⟨10,133⟩,⟨11,0⟩,⟨11,4⟩,⟨11,6⟩,⟨11,14⟩,⟨11,20⟩,⟨11,26⟩,⟨11,30⟩,⟨11,34⟩,⟨11,40⟩,⟨11,46⟩,⟨11,50⟩,⟨11,54⟩,⟨11,56⟩,⟨11,64⟩,⟨11,70⟩,⟨11,76⟩,⟨11,80⟩,⟨11,84⟩,⟨11,86⟩,⟨11,90⟩,⟨11,96⟩,⟨11,104⟩,⟨11,116⟩,⟨11,124⟩,⟨11,130⟩,⟨12,7⟩,⟨12,13⟩,⟨12,17⟩,⟨12,23⟩,⟨12,25⟩,⟨12,43⟩,⟨12,53⟩,⟨12,55⟩,⟨12,77⟩,⟨12,85⟩,⟨12,103⟩,⟨12,107⟩,⟨12,127⟩,⟨13,2⟩,⟨13,8⟩,⟨13,10⟩,⟨13,12⟩,⟨13,20⟩,⟨13,22⟩,⟨13,28⟩,⟨13,30⟩,⟨13,32⟩,⟨13,38⟩,⟨13,42⟩,⟨13,48⟩,⟨13,58⟩,⟨13,60⟩,⟨13,62⟩,⟨13,68⟩,⟨13,80⟩,⟨13,90⟩,⟨13,100⟩,⟨13,108⟩,⟨13,110⟩,⟨13,112⟩,⟨13,122⟩,⟨13,128⟩,⟨14,1⟩,⟨14,9⟩,⟨14,11⟩,⟨14,15⟩,⟨14,19⟩,⟨14,25⟩,⟨14,41⟩,⟨14,45⟩,⟨14,51⟩,⟨14,55⟩,⟨14,59⟩,⟨14,61⟩,⟨14,65⟩,⟨14,69⟩,⟨14,71⟩,⟨14,75⟩,⟨14,89⟩,⟨14,95⟩,⟨14,111⟩,⟨14,115⟩,⟨15,2⟩,⟨15,4⟩,⟨15,14⟩,⟨15,22⟩,⟨15,28⟩,⟨15,32⟩,⟨15,34⟩,⟨15,38⟩,⟨15,44⟩,⟨15,46⟩,⟨15,56⟩,⟨15,74⟩,⟨15,82⟩,⟨15,86⟩,⟨15,92⟩,⟨15,98⟩,⟨15,116⟩,⟨15,118⟩,⟨15,124⟩,⟨16,1⟩,⟨16,5⟩,⟨16,9⟩,⟨16,19⟩,⟨16,25⟩,⟨16,29⟩,⟨16,31⟩,⟨16,35⟩,⟨16,39⟩,⟨16,45⟩,⟨16,49⟩,⟨16,51⟩,⟨16,65⟩,⟨16,71⟩,⟨16,75⟩,⟨16,85⟩,⟨16,91⟩,⟨16,95⟩,⟨16,101⟩,⟨16,111⟩,⟨16,121⟩,⟨16,125⟩,⟨16,131⟩,⟨17,2⟩,⟨17,8⟩,⟨17,10⟩,⟨17,12⟩,⟨17,18⟩,⟨17,22⟩,⟨17,38⟩,⟨17,40⟩,⟨17,42⟩,⟨17,48⟩,⟨17,50⟩,⟨17,60⟩,⟨17,62⟩,⟨17,70⟩,⟨17,78⟩,⟨17,80⟩,⟨17,82⟩,⟨17,90⟩,⟨17,92⟩,⟨17,100⟩,⟨17,108⟩,⟨17,122⟩,⟨17,128⟩,⟨17,130⟩,⟨17,132⟩,⟨18,5⟩,⟨18,7⟩,⟨18,17⟩,⟨18,23⟩,⟨18,35⟩,⟨18,37⟩,⟨18,65⟩,⟨18,67⟩,⟨18,73⟩,⟨18,83⟩,⟨18,85⟩,⟨18,95⟩,⟨18,97⟩,⟨18,113⟩,⟨18,127⟩,⟨19,0⟩,⟨19,6⟩,⟨19,10⟩,⟨19,14⟩,⟨19,16⟩,⟨19,20⟩,⟨19,24⟩,⟨19,36⟩,⟨19,44⟩,⟨19,46⟩,⟨19,50⟩,⟨19,64⟩,⟨19,70⟩,⟨19,80⟩,⟨19,84⟩,⟨19,86⟩,⟨19,90⟩,⟨19,104⟩,⟨19,106⟩,⟨19,124⟩,⟨20,1⟩,⟨20,3⟩,⟨20,7⟩,⟨20,11⟩,⟨20,13⟩,⟨20,19⟩,⟨20,23⟩,⟨20,27⟩,⟨20,31⟩,⟨20,33⟩,⟨20,41⟩,⟨20,47⟩,⟨20,49⟩,⟨20,51⟩,⟨20,53⟩,⟨20,59⟩,⟨20,67⟩,⟨20,71⟩,⟨20,77⟩,⟨20,81⟩,⟨20,91⟩,⟨20,93⟩,⟨20,101⟩,⟨20,109⟩,⟨20,111⟩,⟨20,119⟩,⟨20,127⟩,⟨20,129⟩,⟨21,4⟩,⟨21,10⟩,⟨21,26⟩,⟨21,34⟩,⟨21,44⟩,⟨21,46⟩,⟨21,76⟩,⟨21,80⟩,⟨21,94⟩,⟨21,104⟩,⟨21,106⟩,⟨21,110⟩,⟨21,124⟩,⟨21,130⟩,⟨22,5⟩,⟨22,13⟩,⟨22,15⟩,⟨22,17⟩,⟨22,23⟩,⟨22,25⟩,⟨22,27⟩,⟨22,35⟩,⟨22,43⟩,⟨22,47⟩,⟨22,57⟩,⟨22,67⟩,⟨22,73⟩,⟨22,87⟩,⟨22,93⟩,⟨22,103⟩,⟨22,107⟩,⟨22,115⟩,⟨22,117⟩,⟨23,0⟩,⟨23,8⟩,⟨23,12⟩,⟨23,18⟩,⟨23,20⟩,⟨23,22⟩,⟨23,30⟩,⟨23,32⟩,⟨23,38⟩,⟨23,40⟩,⟨23,42⟩,⟨23,48⟩,⟨23,60⟩,⟨23,62⟩,⟨23,68⟩,⟨23,82⟩,⟨23,88⟩,⟨23,90⟩,⟨23,98⟩,⟨23,100⟩,⟨23,120⟩,⟨23,122⟩,⟨24,1⟩,⟨24,5⟩,⟨24,19⟩,⟨24,25⟩,⟨24,35⟩,⟨24,59⟩,⟨24,61⟩,⟨24,65⟩,⟨24,95⟩,⟨24,109⟩,⟨24,119⟩,⟨24,121⟩,⟨24,131⟩,⟨25,4⟩,⟨25,6⟩,⟨25,12⟩,⟨25,14⟩,⟨25,16⟩,⟨25,22⟩,⟨25,24⟩,⟨25,26⟩,⟨25,28⟩,⟨25,38⟩,⟨25,42⟩,⟨25,46⟩,⟨25,52⟩,⟨25,54⟩,⟨25,56⟩,⟨25,58⟩,⟨25,64⟩,⟨25,74⟩,⟨25,78⟩,⟨25,82⟩,⟨25,84⟩,⟨25,88⟩,⟨25,94⟩,⟨25,108⟩,⟨25,116⟩,⟨25,118⟩,⟨25,124⟩,⟨26,1⟩,⟨26,5⟩,⟨26,9⟩,⟨26,11⟩,⟨26,21⟩,⟨26,25⟩,⟨26,31⟩,⟨26,35⟩,⟨26,41⟩,⟨26,55⟩,⟨26,59⟩,⟨26,61⟩,⟨26,69⟩,⟨26,71⟩,⟨26,75⟩,⟨26,79⟩,⟨26,81⟩,⟨26,85⟩,⟨26,89⟩,⟨26,99⟩,⟨26,105⟩,⟨26,115⟩,⟨26,125⟩,⟨26,129⟩,⟨26,131⟩,⟨27,2⟩,⟨27,10⟩,⟨27,20⟩,⟨27,22⟩,⟨27,32⟩,⟨27,50⟩,⟨27,52⟩,⟨27,58⟩,⟨27,80⟩,⟨27,98⟩,⟨27,100⟩,⟨27,110⟩,⟨27,118⟩,⟨28,5⟩,⟨28,13⟩,⟨28,15⟩,⟨28,25⟩,⟨28,33⟩,⟨28,37⟩,⟨28,43⟩,⟨28,53⟩,⟨28,65⟩,⟨28,67⟩,⟨28,73⟩,⟨28,83⟩,⟨28,85⟩,⟨28,87⟩,⟨28,93⟩,⟨28,97⟩,⟨28,103⟩,⟨28,113⟩,⟨28,115⟩,⟨28,123⟩,⟨29,4⟩,⟨29,6⟩,⟨29,10⟩,⟨29,16⟩,⟨29,30⟩,⟨29,34⟩,⟨29,36⟩,⟨29,40⟩,⟨29,44⟩,⟨29,46⟩,⟨29,60⟩,⟨29,64⟩,⟨29,66⟩,⟨29,70⟩,⟨29,74⟩,⟨29,86⟩,⟨29,90⟩,⟨29,94⟩,⟨29,104⟩,⟨29,110⟩,⟨29,120⟩,⟨29,124⟩,⟨30,11⟩,⟨30,13⟩,⟨30,23⟩,⟨30,29⟩,⟨30,31⟩,⟨30,37⟩,⟨30,43⟩,⟨30,47⟩,⟨30,49⟩,⟨30,53⟩,⟨30,61⟩,⟨30,73⟩,⟨30,77⟩,⟨30,83⟩,⟨30,89⟩,⟨30,91⟩,⟨30,109⟩,⟨30,113⟩,⟨30,119⟩,⟨30,121⟩,⟨30,127⟩,⟨31,0⟩,⟨31,4⟩,⟨31,6⟩,⟨31,10⟩,⟨31,16⟩,⟨31,20⟩,⟨31,26⟩,⟨31,30⟩,⟨31,44⟩,⟨31,50⟩,⟨31,54⟩,⟨31,60⟩,⟨31,70⟩,⟨31,76⟩,⟨31,84⟩,⟨31,96⟩,⟨31,104⟩,⟨31,106⟩,⟨31,120⟩,⟨32,3⟩,⟨32,5⟩,⟨32,13⟩,⟨32,15⟩,⟨32,23⟩,⟨32,27⟩,⟨32,33⟩,⟨32,37⟩,⟨32,45⟩,⟨32,53⟩,⟨32,55⟩,⟨32,57⟩,⟨32,63⟩,⟨32,73⟩,⟨32,97⟩,⟨32,103⟩,⟨32,105⟩,⟨32,107⟩,⟨32,115⟩,⟨32,117⟩,⟨32,125⟩,⟨33,2⟩,⟨33,8⟩,⟨33,20⟩,⟨33,28⟩,⟨33,32⟩,⟨33,40⟩,⟨33,52⟩,⟨33,62⟩,⟨33,80⟩,⟨33,112⟩,⟨33,118⟩,⟨33,122⟩,⟨34,5⟩,⟨34,9⟩,⟨34,11⟩,⟨34,15⟩,⟨34,21⟩,⟨34,29⟩,⟨34,35⟩,⟨34,39⟩,⟨34,41⟩,⟨34,45⟩,⟨34,49⟩,⟨34,59⟩,⟨34,61⟩,⟨34,65⟩,⟨34,71⟩,⟨34,75⟩,⟨34,81⟩,⟨34,91⟩,⟨34,95⟩,⟨34,99⟩,⟨34,109⟩,⟨34,111⟩,⟨34,121⟩,⟨35,2⟩,⟨35,8⟩,⟨35,16⟩,⟨35,18⟩,⟨35,22⟩,⟨35,24⟩,⟨35,26⟩,⟨35,34⟩,⟨35,36⟩,⟨35,48⟩,⟨35,52⟩,⟨35,66⟩,⟨35,68⟩,⟨35,74⟩,⟨35,76⟩,⟨35,78⟩,⟨35,82⟩,⟨35,88⟩,⟨35,92⟩,⟨35,94⟩,⟨35,104⟩,⟨35,108⟩,⟨35,114⟩,⟨35,118⟩,⟨35,128⟩,⟨36,1⟩,⟨36,5⟩,⟨36,19⟩,⟨36,29⟩,⟨36,35⟩,⟨36,49⟩,⟨36,65⟩,⟨36,71⟩,⟨36,79⟩,⟨36,85⟩,⟨36,95⟩,⟨36,101⟩,⟨36,109⟩,⟨36,121⟩,⟨36,125⟩,⟨37,2⟩,⟨37,8⟩,⟨37,18⟩,⟨37,28⟩,⟨37,30⟩,⟨37,32⟩,⟨37,40⟩,⟨37,48⟩,⟨37,52⟩,⟨37,58⟩,⟨37,60⟩,⟨37,70⟩,⟨37,72⟩,⟨37,82⟩,⟨37,92⟩,⟨37,98⟩,⟨37,100⟩,⟨37,108⟩,⟨37,110⟩,⟨37,112⟩,⟨37,122⟩,⟨38,3⟩,⟨38,7⟩,⟨38,13⟩,⟨38,15⟩,⟨38,17⟩,⟨38,23⟩,⟨38,25⟩,⟨38,45⟩,⟨38,53⟩,⟨38,63⟩,⟨38,65⟩,⟨38,75⟩,⟨38,85⟩,⟨38,87⟩,⟨38,93⟩,⟨38,97⟩,⟨38,107⟩,⟨38,115⟩,⟨38,123⟩,⟨38,127⟩,⟨39,10⟩,⟨39,16⟩,⟨39,34⟩,⟨39,40⟩,⟨39,44⟩,⟨39,46⟩,⟨39,50⟩,⟨39,56⟩,⟨39,70⟩,⟨39,74⟩,⟨39,76⟩,⟨39,94⟩,⟨39,106⟩,⟨40,1⟩,⟨40,3⟩,⟨40,11⟩,⟨40,17⟩,⟨40,23⟩,⟨40,29⟩,⟨40,33⟩,⟨40,37⟩,⟨40,39⟩,⟨40,43⟩,⟨40,49⟩,⟨40,51⟩,⟨40,53⟩,⟨40,59⟩,⟨40,63⟩,⟨40,67⟩,⟨40,69⟩,⟨40,77⟩,⟨40,79⟩,⟨40,81⟩,⟨40,89⟩,⟨40,101⟩,⟨40,107⟩,⟨40,111⟩,⟨40,113⟩,⟨40,117⟩,⟨40,119⟩,⟨40,123⟩,⟨40,127⟩,⟨41,4⟩,⟨41,14⟩,⟨41,20⟩,⟨41,26⟩,⟨41,34⟩,⟨41,44⟩,⟨41,46⟩,⟨41,54⟩,⟨41,56⟩,⟨41,60⟩,⟨41,66⟩,⟨41,70⟩,⟨41,76⟩,⟨41,80⟩,⟨41,84⟩,⟨41,90⟩,⟨41,100⟩,⟨41,104⟩,⟨41,106⟩,⟨41,110⟩,⟨41,116⟩,⟨42,5⟩,⟨42,13⟩,⟨42,17⟩,⟨42,23⟩,⟨42,25⟩,⟨42,43⟩,⟨42,55⟩,⟨42,95⟩,⟨42,97⟩,⟨42,103⟩,⟨42,113⟩,⟨42,125⟩,⟨43,0⟩,⟨43,8⟩,⟨43,10⟩,⟨43,12⟩,⟨43,22⟩,⟨43,28⟩,⟨43,30⟩,⟨43,40⟩,⟨43,42⟩,⟨43,48⟩,⟨43,50⟩,⟨43,60⟩,⟨43,62⟩,⟨43,68⟩,⟨43,78⟩,⟨43,82⟩,⟨43,90⟩,⟨43,92⟩,⟨43,102⟩,⟨43,108⟩,⟨43,118⟩,⟨43,120⟩,⟨44,9⟩,⟨44,15⟩,⟨44,19⟩,⟨44,21⟩,⟨44,29⟩,⟨44,31⟩,⟨44,39⟩,⟨44,41⟩,⟨44,49⟩,⟨44,59⟩,⟨44,61⟩,⟨44,71⟩,⟨44,75⟩,⟨44,85⟩,⟨44,89⟩,⟨44,115⟩,⟨44,119⟩,⟨45,2⟩,⟨45,8⟩,⟨45,14⟩,⟨45,16⟩,⟨45,32⟩,⟨45,34⟩,⟨45,38⟩,⟨45,52⟩,⟨45,62⟩,⟨45,64⟩,⟨45,86⟩,⟨45,88⟩,⟨45,94⟩,⟨45,104⟩,⟨45,124⟩,⟨46,5⟩,⟨46,11⟩,⟨46,15⟩,⟨46,19⟩,⟨46,21⟩,⟨46,25⟩,⟨46,29⟩,⟨46,39⟩,⟨46,41⟩,⟨46,49⟩,⟨46,75⟩,⟨46,81⟩,⟨46,85⟩,⟨46,89⟩,⟨46,109⟩,⟨46,111⟩,⟨47,0⟩,⟨47,2⟩,⟨47,8⟩,⟨47,10⟩,⟨47,20⟩,⟨47,22⟩,⟨47,30⟩,⟨47,48⟩,⟨47,58⟩,⟨47,62⟩,⟨47,68⟩,⟨47,70⟩,⟨47,72⟩,⟨47,78⟩,⟨47,80⟩,⟨47,82⟩,⟨47,98⟩,⟨47,102⟩,⟨47,108⟩,⟨47,112⟩,⟨47,122⟩,⟨48,13⟩,⟨48,17⟩,⟨48,23⟩,⟨48,35⟩,⟨48,37⟩,⟨48,43⟩,⟨48,47⟩,⟨48,53⟩,⟨48,65⟩,⟨48,67⟩,⟨48,77⟩,⟨48,95⟩,⟨48,113⟩,⟨49,4⟩,⟨49,6⟩,⟨49,16⟩,⟨49,20⟩,⟨49,30⟩,⟨49,34⟩,⟨49,36⟩,⟨49,40⟩,⟨49,44⟩,⟨49,46⟩,⟨49,74⟩,⟨49,90⟩,⟨49,96⟩,⟨49,100⟩,⟨49,104⟩,⟨50,7⟩,⟨50,11⟩,⟨50,17⟩,⟨50,19⟩,⟨50,27⟩,⟨50,31⟩,⟨50,39⟩,⟨50,43⟩,⟨50,51⟩,⟨50,53⟩,⟨50,57⟩,⟨50,59⟩,⟨50,61⟩,⟨50,63⟩,⟨50,71⟩,⟨50,73⟩,⟨50,77⟩,⟨50,79⟩,⟨50,87⟩,⟨50,91⟩,⟨50,93⟩,⟨50,97⟩,⟨50,99⟩,⟨50,103⟩,⟨50,111⟩,⟨50,113⟩,⟨50,117⟩,⟨50,119⟩,⟨51,4⟩,⟨51,14⟩,⟨51,16⟩,⟨51,20⟩,⟨51,40⟩,⟨51,50⟩,⟨51,56⟩,⟨51,76⟩,⟨51,80⟩,⟨51,94⟩,⟨51,100⟩,⟨51,104⟩,⟨51,116⟩,⟨52,3⟩,⟨52,5⟩,⟨52,7⟩,⟨52,25⟩,⟨52,27⟩,⟨52,33⟩,⟨52,35⟩,⟨52,37⟩,⟨52,45⟩,⟨52,57⟩,⟨52,63⟩,⟨52,67⟩,⟨52,75⟩,⟨52,85⟩,⟨52,87⟩,⟨52,93⟩,⟨52,97⟩,⟨52,103⟩,⟨52,105⟩,⟨52,107⟩,⟨52,113⟩,⟨53,10⟩,⟨53,12⟩,⟨53,20⟩,⟨53,28⟩,⟨53,30⟩,⟨53,32⟩,⟨53,38⟩,⟨53,40⟩,⟨53,48⟩,⟨53,50⟩,⟨53,58⟩,⟨53,62⟩,⟨53,68⟩,⟨53,72⟩,⟨53,78⟩,⟨53,80⟩,⟨53,82⟩,⟨53,90⟩,⟨53,92⟩,⟨53,98⟩,⟨53,100⟩,⟨53,120⟩,⟨54,1⟩,⟨54,11⟩,⟨54,25⟩,⟨54,31⟩,⟨54,41⟩,⟨54,59⟩,⟨54,61⟩,⟨54,79⟩,⟨54,85⟩,⟨54,89⟩,⟨54,91⟩,⟨54,95⟩,⟨54,109⟩,⟨54,115⟩,⟨54,119⟩,⟨55,4⟩,⟨55,6⟩,⟨55,8⟩,⟨55,12⟩,⟨55,14⟩,⟨55,26⟩,⟨55,32⟩,⟨55,42⟩,⟨55,58⟩,⟨55,62⟩,⟨55,64⟩,⟨55,68⟩,⟨55,72⟩,⟨55,74⟩,⟨55,78⟩,⟨55,82⟩,⟨55,92⟩,⟨55,96⟩,⟨55,104⟩,⟨55,112⟩,⟨55,116⟩,⟨56,1⟩,⟨56,9⟩,⟨56,11⟩,⟨56,15⟩,⟨56,25⟩,⟨56,39⟩,⟨56,41⟩,⟨56,51⟩,⟨56,61⟩,⟨56,75⟩,⟨56,79⟩,⟨56,81⟩,⟨56,89⟩,⟨56,95⟩,⟨56,101⟩,⟨56,109⟩,⟨56,115⟩,⟨57,2⟩,⟨57,8⟩,⟨57,22⟩,⟨57,32⟩,⟨57,50⟩,⟨57,52⟩,⟨57,68⟩,⟨57,80⟩,⟨57,82⟩,⟨57,88⟩,⟨57,98⟩,⟨57,100⟩,⟨57,110⟩,⟨58,3⟩,⟨58,5⟩,⟨58,7⟩,⟨58,13⟩,⟨58,25⟩,⟨58,27⟩,⟨58,37⟩,⟨58,47⟩,⟨58,53⟩,⟨58,55⟩,⟨58,63⟩,⟨58,65⟩,⟨58,67⟩,⟨58,73⟩,⟨58,77⟩,⟨58,83⟩,⟨58,85⟩,⟨58,105⟩,⟨58,107⟩,⟨58,117⟩,⟨59,0⟩,⟨59,6⟩,⟨59,10⟩,⟨59,14⟩,⟨59,20⟩,⟨59,24⟩,⟨59,26⟩,⟨59,34⟩,⟨59,40⟩,⟨59,44⟩,⟨59,50⟩,⟨59,54⟩,⟨59,64⟩,⟨59,76⟩,⟨59,96⟩,⟨59,106⟩,⟨59,110⟩,⟨59,114⟩,⟨59,116⟩,⟨60,13⟩,⟨60,17⟩,⟨60,23⟩,⟨60,29⟩,⟨60,31⟩,⟨60,37⟩,⟨60,41⟩,⟨60,43⟩,⟨60,61⟩,⟨60,67⟩,⟨60,71⟩,⟨60,73⟩,⟨60,97⟩,⟨60,113⟩,⟨60,119⟩,⟨61,10⟩,⟨61,14⟩,⟨61,24⟩,⟨61,26⟩,⟨61,30⟩,⟨61,34⟩,⟨61,44⟩,⟨61,50⟩,⟨61,54⟩,⟨61,56⟩,⟨61,60⟩,⟨61,64⟩,⟨61,76⟩,⟨61,86⟩,⟨61,90⟩,⟨61,100⟩,⟨61,104⟩,⟨61,106⟩,⟨62,3⟩,⟨62,13⟩,⟨62,17⟩,⟨62,23⟩,⟨62,33⟩,⟨62,43⟩,⟨62,45⟩,⟨62,47⟩,⟨62,53⟩,⟨62,55⟩,⟨62,65⟩,⟨62,73⟩,⟨62,83⟩,⟨62,85⟩,⟨62,105⟩,⟨63,32⟩,⟨63,38⟩,⟨63,40⟩,⟨63,50⟩,⟨63,52⟩,⟨63,58⟩,⟨63,80⟩,⟨63,92⟩,⟨63,110⟩,⟨64,9⟩,⟨64,11⟩,⟨64,19⟩,⟨64,25⟩,⟨64,29⟩,⟨64,45⟩,⟨64,55⟩,⟨64,59⟩,⟨64,61⟩,⟨64,71⟩,⟨64,75⟩,⟨64,79⟩,⟨64,81⟩,⟨64,85⟩,⟨64,91⟩,⟨64,95⟩,⟨64,105⟩,⟨64,111⟩,⟨64,115⟩,⟨65,2⟩,⟨65,4⟩,⟨65,6⟩,⟨65,8⟩,⟨65,14⟩,⟨65,16⟩,⟨65,18⟩,⟨65,24⟩,⟨65,28⟩,⟨65,34⟩,⟨65,36⟩,⟨65,38⟩,⟨65,48⟩,⟨65,58⟩,⟨65,62⟩,⟨65,66⟩,⟨65,68⟩,⟨65,82⟩,⟨65,86⟩,⟨65,88⟩,⟨65,92⟩,⟨65,96⟩,⟨65,98⟩,⟨65,102⟩,⟨65,106⟩,⟨65,108⟩,⟨65,116⟩,⟨66,1⟩,⟨66,29⟩,⟨66,35⟩,⟨66,41⟩,⟨66,65⟩,⟨66,71⟩,⟨66,79⟩,⟨66,89⟩,⟨66,91⟩,⟨66,95⟩,⟨66,101⟩,⟨66,115⟩,⟨67,0⟩,⟨67,2⟩,⟨67,18⟩,⟨67,20⟩,⟨67,22⟩,⟨67,28⟩,⟨67,40⟩,⟨67,48⟩,⟨67,52⟩,⟨67,58⟩,⟨67,60⟩,⟨67,80⟩,⟨67,82⟩,⟨67,90⟩,⟨67,92⟩,⟨67,100⟩,⟨67,112⟩,⟨68,5⟩,⟨68,7⟩,⟨68,13⟩,⟨68,23⟩,⟨68,35⟩,⟨68,43⟩,⟨68,47⟩,⟨68,53⟩,⟨68,55⟩,⟨68,57⟩,⟨68,65⟩,⟨68,95⟩,⟨68,97⟩,⟨68,103⟩,⟨68,105⟩,⟨68,107⟩,⟨68,113⟩,⟨69,10⟩,⟨69,14⟩,⟨69,26⟩,⟨69,40⟩,⟨69,70⟩,⟨69,80⟩,⟨69,86⟩,⟨69,94⟩,⟨70,3⟩,⟨70,11⟩,⟨70,17⟩,⟨70,19⟩,⟨70,29⟩,⟨70,31⟩,⟨70,37⟩,⟨70,39⟩,⟨70,41⟩,⟨70,47⟩,⟨70,69⟩,⟨70,71⟩,⟨70,83⟩,⟨70,89⟩,⟨70,101⟩,⟨70,107⟩,⟨70,113⟩,⟨71,0⟩,⟨71,6⟩,⟨71,14⟩,⟨71,16⟩,⟨71,20⟩,⟨71,26⟩,⟨71,34⟩,⟨71,36⟩,⟨71,44⟩,⟨71,50⟩,⟨71,60⟩,⟨71,64⟩,⟨71,66⟩,⟨71,70⟩,⟨71,84⟩,⟨71,86⟩,⟨71,94⟩,⟨72,5⟩,⟨72,7⟩,⟨72,37⟩,⟨72,47⟩,⟨72,53⟩,⟨72,55⟩,⟨72,73⟩,⟨72,77⟩,⟨72,83⟩,⟨72,85⟩,⟨72,97⟩,⟨72,107⟩,⟨73,2⟩,⟨73,8⟩,⟨73,18⟩,⟨73,22⟩,⟨73,28⟩,⟨73,30⟩,⟨73,32⟩,⟨73,50⟩,⟨73,58⟩,⟨73,60⟩,⟨73,62⟩,⟨73,72⟩,⟨73,100⟩,⟨73,102⟩,⟨73,108⟩,⟨74,1⟩,⟨74,5⟩,⟨74,9⟩,⟨74,15⟩,⟨74,25⟩,⟨74,29⟩,⟨74,35⟩,⟨74,39⟩,⟨74,49⟩,⟨74,55⟩,⟨74,79⟩,⟨74,81⟩,⟨74,89⟩,⟨74,91⟩,⟨74,99⟩,⟨75,4⟩,⟨75,8⟩,⟨75,14⟩,⟨75,16⟩,⟨75,26⟩,⟨75,34⟩,⟨75,38⟩,⟨75,44⟩,⟨75,46⟩,⟨75,52⟩,⟨75,56⟩,⟨75,64⟩,⟨75,94⟩,⟨76,5⟩,⟨76,9⟩,⟨76,11⟩,⟨76,21⟩,⟨76,31⟩,⟨76,35⟩,⟨76,39⟩,⟨76,41⟩,⟨76,51⟩,⟨76,59⟩,⟨76,61⟩,⟨76,85⟩,⟨76,89⟩,⟨76,91⟩,⟨76,109⟩,⟨77,10⟩,⟨77,12⟩,⟨77,20⟩,⟨77,30⟩,⟨77,40⟩,⟨77,48⟩,⟨77,50⟩,⟨77,58⟩,⟨77,72⟩,⟨77,80⟩,⟨77,82⟩,⟨77,90⟩,⟨77,102⟩,⟨78,7⟩,⟨78,17⟩,⟨78,25⟩,⟨78,35⟩,⟨78,43⟩,⟨78,47⟩,⟨78,53⟩,⟨78,55⟩,⟨78,83⟩,⟨78,85⟩,⟨78,97⟩,⟨78,103⟩,⟨79,0⟩,⟨79,4⟩,⟨79,6⟩,⟨79,26⟩,⟨79,36⟩,⟨79,40⟩,⟨79,50⟩,⟨79,54⟩,⟨79,56⟩,⟨79,64⟩,⟨79,66⟩,⟨79,74⟩,⟨79,80⟩,⟨79,84⟩,⟨79,90⟩,⟨79,94⟩,⟨79,106⟩,⟨80,7⟩,⟨80,9⟩,⟨80,11⟩,⟨80,13⟩,⟨80,17⟩,⟨80,19⟩,⟨80,21⟩,⟨80,27⟩,⟨80,33⟩,⟨80,41⟩,⟨80,47⟩,⟨80,51⟩,⟨80,53⟩,⟨80,57⟩,⟨80,63⟩,⟨80,67⟩,⟨80,69⟩,⟨80,77⟩,⟨80,79⟩,⟨80,89⟩,⟨80,97⟩,⟨81,4⟩,⟨81,10⟩,⟨81,20⟩,⟨81,26⟩,⟨81,34⟩,⟨81,40⟩,⟨81,46⟩,⟨81,56⟩,⟨81,64⟩,⟨81,74⟩,⟨81,100⟩,⟨81,104⟩,⟨82,3⟩,⟨82,15⟩,⟨82,17⟩,⟨82,23⟩,⟨82,25⟩,⟨82,35⟩,⟨82,37⟩,⟨82,43⟩,⟨82,47⟩,⟨82,53⟩,⟨82,55⟩,⟨82,57⟩,⟨82,65⟩,⟨82,67⟩,⟨82,77⟩,⟨82,83⟩,⟨82,87⟩,⟨82,93⟩,⟨82,95⟩,⟨82,103⟩,⟨82,105⟩,⟨83,0⟩,⟨83,18⟩,⟨83,28⟩,⟨83,30⟩,⟨83,58⟩,⟨83,62⟩,⟨83,70⟩,⟨83,72⟩,⟨83,78⟩,⟨83,82⟩,⟨83,88⟩,⟨83,98⟩,⟨83,100⟩,⟨83,102⟩,⟨84,1⟩,⟨84,11⟩,⟨84,19⟩,⟨84,25⟩,⟨84,31⟩,⟨84,41⟩,⟨84,71⟩,⟨84,79⟩,⟨84,85⟩,⟨84,101⟩,⟨85,2⟩,⟨85,12⟩,⟨85,16⟩,⟨85,18⟩,⟨85,26⟩,⟨85,28⟩,⟨85,36⟩,⟨85,38⟩,⟨85,44⟩,⟨85,46⟩,⟨85,52⟩,⟨85,54⟩,⟨85,58⟩,⟨85,62⟩,⟨85,64⟩,⟨85,72⟩,⟨85,76⟩,⟨85,78⟩,⟨85,84⟩,⟨85,86⟩,⟨85,88⟩,⟨85,94⟩,⟨85,98⟩,⟨86,9⟩,⟨86,11⟩,⟨86,15⟩,⟨86,19⟩,⟨86,29⟩,⟨86,45⟩,⟨86,61⟩,⟨86,65⟩,⟨86,69⟩,⟨86,71⟩,⟨86,85⟩,⟨86,95⟩,⟨86,101⟩,⟨87,2⟩,⟨87,10⟩,⟨87,22⟩,⟨87,28⟩,⟨87,38⟩,⟨87,50⟩,⟨87,52⟩,⟨87,82⟩,⟨87,88⟩,⟨87,92⟩,⟨87,100⟩,⟨88,3⟩,⟨88,7⟩,⟨88,23⟩,⟨88,25⟩,⟨88,35⟩,⟨88,45⟩,⟨88,57⟩,⟨88,65⟩,⟨88,83⟩,⟨88,85⟩,⟨88,87⟩,⟨89,4⟩,⟨89,14⟩,⟨89,26⟩,⟨89,30⟩,⟨89,40⟩,⟨89,44⟩,⟨89,46⟩,⟨89,54⟩,⟨89,56⟩,⟨89,66⟩,⟨89,70⟩,⟨89,74⟩,⟨89,76⟩,⟨89,80⟩,⟨89,96⟩,⟨90,1⟩,⟨90,11⟩,⟨90,13⟩,⟨90,17⟩,⟨90,19⟩,⟨90,23⟩,⟨90,29⟩,⟨90,41⟩,⟨90,43⟩,⟨90,49⟩,⟨90,53⟩,⟨90,61⟩,⟨90,67⟩,⟨90,77⟩,⟨90,79⟩,⟨90,91⟩,⟨90,97⟩,⟨91,4⟩,⟨91,6⟩,⟨91,16⟩,⟨91,20⟩,⟨91,30⟩,⟨91,34⟩,⟨91,50⟩,⟨91,54⟩,⟨91,64⟩,⟨91,66⟩,⟨91,74⟩,⟨91,76⟩,⟨91,90⟩,⟨91,94⟩,⟨91,96⟩,⟨92,7⟩,⟨92,15⟩,⟨92,17⟩,⟨92,35⟩,⟨92,37⟩,⟨92,43⟩,⟨92,53⟩,⟨92,55⟩,⟨92,63⟩,⟨92,65⟩,⟨92,67⟩,⟨92,87⟩,⟨92,95⟩,⟨93,8⟩,⟨93,20⟩,⟨93,22⟩,⟨93,28⟩,⟨93,38⟩,⟨93,50⟩,⟨93,52⟩,⟨93,82⟩,⟨94,1⟩,⟨94,5⟩,⟨94,21⟩,⟨94,25⟩,⟨94,29⟩,⟨94,35⟩,⟨94,39⟩,⟨94,45⟩,⟨94,51⟩,⟨94,69⟩,⟨94,71⟩,⟨94,75⟩,⟨94,79⟩,⟨94,85⟩,⟨94,91⟩,⟨95,2⟩,⟨95,4⟩,⟨95,14⟩,⟨95,16⟩,⟨95,18⟩,⟨95,24⟩,⟨95,34⟩,⟨95,36⟩,⟨95,42⟩,⟨95,48⟩,⟨95,54⟩,⟨95,56⟩,⟨95,64⟩,⟨95,66⟩,⟨95,68⟩,⟨95,82⟩,⟨95,86⟩,⟨95,92⟩,⟨96,5⟩,⟨96,11⟩,⟨96,31⟩,⟨96,49⟩,⟨96,55⟩,⟨96,59⟩,⟨96,65⟩,⟨96,89⟩,⟨96,91⟩,⟨97,2⟩,⟨97,8⟩,⟨97,18⟩,⟨97,28⟩,⟨97,32⟩,⟨97,38⟩,⟨97,42⟩,⟨97,50⟩,⟨97,52⟩,⟨97,60⟩,⟨97,68⟩,⟨97,72⟩,⟨97,78⟩,⟨97,80⟩,⟨97,90⟩,⟨98,3⟩,⟨98,5⟩,⟨98,15⟩,⟨98,23⟩,⟨98,27⟩,⟨98,37⟩,⟨98,47⟩,⟨98,53⟩,⟨98,57⟩,⟨98,65⟩,⟨98,83⟩,⟨98,85⟩,⟨99,4⟩,⟨99,10⟩,⟨99,26⟩,⟨99,34⟩,⟨99,50⟩,⟨99,74⟩,⟨100,3⟩,⟨100,13⟩,⟨100,17⟩,⟨100,23⟩,⟨100,27⟩,⟨100,37⟩,⟨100,41⟩,⟨100,49⟩,⟨100,51⟩,⟨100,53⟩,⟨100,57⟩,⟨100,61⟩,⟨100,67⟩,⟨100,73⟩,⟨100,81⟩,⟨100,83⟩,⟨100,87⟩,⟨101,10⟩,⟨101,16⟩,⟨101,20⟩,⟨101,36⟩,⟨101,40⟩,⟨101,56⟩,⟨101,66⟩,⟨101,70⟩,⟨101,84⟩,⟨101,86⟩,⟨102,5⟩,⟨102,7⟩,⟨102,43⟩,⟨102,47⟩,⟨102,65⟩,⟨102,73⟩,⟨102,77⟩,⟨102,83⟩,⟨103,0⟩,⟨103,2⟩,⟨103,10⟩,⟨103,12⟩,⟨103,22⟩,⟨103,28⟩,⟨103,32⟩,⟨103,42⟩,⟨103,50⟩,⟨103,52⟩,⟨103,68⟩,⟨103,78⟩,⟨103,82⟩,⟨104,11⟩,⟨104,19⟩,⟨104,21⟩,⟨104,29⟩,⟨104,31⟩,⟨104,35⟩,⟨104,41⟩,⟨104,45⟩,⟨104,49⟩,⟨104,51⟩,⟨104,55⟩,⟨104,61⟩,⟨104,81⟩,⟨105,26⟩,⟨105,32⟩,⟨105,52⟩,⟨105,58⟩,⟨105,62⟩,⟨105,64⟩,⟨105,68⟩,⟨105,82⟩,⟨106,5⟩,⟨106,9⟩,⟨106,19⟩,⟨106,21⟩,⟨106,31⟩,⟨106,39⟩,⟨106,41⟩,⟨106,59⟩,⟨106,61⟩,⟨106,65⟩,⟨106,79⟩,⟨107,0⟩,⟨107,10⟩,⟨107,12⟩,⟨107,22⟩,⟨107,32⟩,⟨107,38⟩,⟨107,40⟩,⟨107,52⟩,⟨107,58⟩,⟨107,68⟩,⟨107,70⟩,⟨107,72⟩,⟨108,5⟩,⟨108,13⟩,⟨108,17⟩,⟨108,25⟩,⟨108,35⟩,⟨108,37⟩,⟨108,43⟩,⟨108,47⟩,⟨108,65⟩,⟨108,73⟩,⟨109,4⟩,⟨109,10⟩,⟨109,20⟩,⟨109,24⟩,⟨109,30⟩,⟨109,34⟩,⟨109,36⟩,⟨109,46⟩,⟨109,54⟩,⟨109,56⟩,⟨109,76⟩,⟨110,1⟩,⟨110,3⟩,⟨110,7⟩,⟨110,13⟩,⟨110,21⟩,⟨110,27⟩,⟨110,29⟩,⟨110,37⟩,⟨110,41⟩,⟨110,57⟩,⟨110,59⟩,⟨110,63⟩,⟨111,10⟩,⟨111,14⟩,⟨111,16⟩,⟨111,20⟩,⟨111,34⟩,⟨111,40⟩,⟨111,46⟩,⟨111,50⟩,⟨111,64⟩,⟨112,3⟩,⟨112,5⟩,⟨112,13⟩,⟨112,33⟩,⟨112,37⟩,⟨112,47⟩,⟨112,55⟩,⟨112,67⟩,⟨113,18⟩,⟨113,28⟩,⟨113,30⟩,⟨113,40⟩,⟨113,42⟩,⟨113,48⟩,⟨113,50⟩,⟨113,52⟩,⟨113,60⟩,⟨113,68⟩,⟨113,70⟩,⟨114,35⟩,⟨114,59⟩,⟨115,2⟩,⟨115,4⟩,⟨115,14⟩,⟨115,22⟩,⟨115,26⟩,⟨115,28⟩,⟨115,32⟩,⟨115,38⟩,⟨115,44⟩,⟨115,54⟩,⟨115,56⟩,⟨115,64⟩,⟨115,66⟩,⟨116,1⟩,⟨116,9⟩,⟨116,11⟩,⟨116,15⟩,⟨116,25⟩,⟨116,41⟩,⟨116,51⟩,⟨116,55⟩,⟨116,59⟩,⟨116,65⟩,⟨117,2⟩,⟨117,10⟩,⟨117,22⟩,⟨117,32⟩,⟨117,40⟩,⟨117,50⟩,⟨117,58⟩,⟨118,3⟩,⟨118,15⟩,⟨118,25⟩,⟨118,27⟩,⟨118,33⟩,⟨118,35⟩,⟨118,43⟩,⟨119,4⟩,⟨119,6⟩,⟨119,20⟩,⟨119,24⟩,⟨119,30⟩,⟨119,40⟩,⟨119,44⟩,⟨119,50⟩,⟨119,54⟩,⟨119,60⟩,⟨120,1⟩,⟨120,7⟩,⟨120,23⟩,⟨120,29⟩,⟨120,31⟩,⟨120,43⟩,⟨120,53⟩,⟨121,4⟩,⟨121,10⟩,⟨121,16⟩,⟨121,24⟩,⟨121,30⟩,⟨121,34⟩,⟨121,36⟩,⟨122,13⟩,⟨122,17⟩,⟨122,23⟩,⟨122,33⟩,⟨122,37⟩,⟨122,47⟩,⟨123,8⟩,⟨123,28⟩,⟨123,38⟩,⟨123,40⟩,⟨124,1⟩,⟨124,5⟩,⟨124,11⟩,⟨124,15⟩,⟨124,19⟩,⟨124,21⟩,⟨124,25⟩,⟨124,29⟩,⟨124,45⟩,⟨125,2⟩,⟨125,4⟩,⟨125,6⟩,⟨125,16⟩,⟨125,26⟩,⟨125,32⟩,⟨125,36⟩,⟨125,42⟩,⟨126,1⟩,⟨126,5⟩,⟨127,0⟩,⟨127,8⟩,⟨127,10⟩,⟨127,12⟩,⟨127,18⟩,⟨127,20⟩,⟨127,30⟩,⟨127,38⟩,⟨127,40⟩,⟨128,7⟩,⟨128,13⟩,⟨128,17⟩,⟨128,35⟩,⟨129,4⟩,⟨129,10⟩,⟨129,20⟩,⟨129,26⟩,⟨130,1⟩,⟨130,9⟩,⟨130,11⟩,⟨130,17⟩,⟨130,21⟩,⟨131,0⟩,⟨131,16⟩,⟨131,24⟩,⟨131,26⟩,⟨132,5⟩,⟨132,17⟩,⟨133,10⟩]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 200000000 in
lemma eqPool : fullGrid = pool := by decide +kernel

lemma grab_ok (d : Deck) (k : ℕ) : readAt d k=empty ∨ readAt d k ∈ entries d := by
  by_cases h : k ≤ d.2
  · exact .inr (List.mem_map.mpr ⟨k,List.mem_range.mpr (by omega),rfl⟩)
  · left; unfold readAt;rw [ite_eq_left (by omega)]
def extract (p : G) (l : Deck) (code : ℕ) : List G :=
  if code=0 then [] else
    ([readAt l (code % 4096),readAt l (code/4096 % 4096),readAt l (code/16777216 % 4096)].filter
      (fun t => t.1.1 == p)).map fun t => t.1.2

def visit (e f : G) (l : Deck) : List G → List ℕ → Bool
  | [],_ => true
  | _::_,[] => false
  | p::ps,k::ks => (decide (7*(e*f).norm.natAbs < p.norm.natAbs) || dv p (3*e*f) ||
      rootsOK p (e*f^2) (extract p l k)) && visit e f l ps ks
end Cb
namespace Cb
open Ideal
lemma findRoot {e f p : G} (hp : Prime p) (N : ℕ) (hn : p.norm.natAbs ≤ N)
    (h : ¬p ∣ 3*e*f) (l : Deck) (hn' : N ≤ 17878)
    (hok : ∀ k : G, k ∈ pool → k=p → ∃ c, (decide (N < k.norm.natAbs) || dv k (3*e*f) ||
      rootsOK k (e*f^2) (extract k (l) c)) = true)
    (hu0 : 0 < p.re) (hv0 : 0 ≤ p.im) : meets e f p (entries l) := by
  intro L _ _ F u hz hq hu
  let _ := Fintype.ofFinite L
  obtain ⟨m,hm,k,hp',hk⟩ := FiniteField.card' L
  rw [Nat.card_eq_fintype_card,hk] at hq
  have hm' : p.norm.natAbs.minFac=m := by
    rw [← hq]
    have ht : 1 < m^(k:ℕ) := one_lt_pow₀ hp'.one_lt k.ne_zero
    have hmin := Nat.minFac_prime ht.ne'
    exact (Nat.prime_dvd_prime_iff_eq hmin hp').mp (hmin.dvd_of_dvd_pow (Nat.minFac_dvd _))
  have hh : 1 < p.norm.natAbs := hq ▸ one_lt_pow₀ hp'.one_lt k.ne_zero
  have hd : dv p (p.norm.natAbs.minFac:G)=true :=
    (dvIff hp.ne_zero).mpr ((hz _).mp (by rw [hm',map_natCast,CharP.cast_eq_zero L m]))
  have sk : ¬ (p.norm.natAbs ≠ p.norm.natAbs.minFac ∧ p.norm.natAbs.minFac % 4 ≠ 3) := by
    rw [hm']
    rintro ⟨he,hh'⟩
    have h2 : m^2 ≤ p.norm.natAbs := by
      have hk' : 2 ≤ (k:ℕ) := by
        have ht := k.pos
        by_contra! he'
        rw [show (k:ℕ)=1 by omega,pow_one] at hq
        exact he hq.symm
      exact (Nat.pow_le_pow_right hp'.pos hk').trans hq.le
    have hy := (dvIff hp.ne_zero).mp hd
    rw [hm'] at hy
    obtain ⟨y,hy⟩ := hy
    have hm0 : ((m:G).norm).natAbs=m^2 := by simp [Zsqrtd.norm_natCast,Int.natAbs_mul,sq]
    have hx := (Nat.cast_ne_zero.mpr hp'.ne_zero : (m:G) ≠ 0)
    rw [hy] at hx hm0
    rw [Zsqrtd.norm_mul,Int.natAbs_mul] at hm0
    have hpos := Int.natAbs_pos.mpr (GaussianInt.norm_eq_zero.not.mpr (right_ne_zero_of_mul hx))
    have hu : IsUnit y := Zsqrtd.norm_eq_one_iff.mp (by nlinarith)
    have : Fact m.Prime := ⟨hp'⟩
    apply hh'
    rw [← GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime m,hy]
    obtain ⟨w,rfl⟩ := hu
    exact (Associated.prime (show Associated p (p*w.val) from ⟨w,rfl⟩)) hp
  have hx : F (e*f^2) ≠ 0 := by
    rw [Ne,hz]
    intro he
    apply h
    rw [mul_assoc]
    apply dvd_mul_of_dvd_right
    exact hp.dvd_mul.mpr ((hp.dvd_mul.mp he).imp_right (fun ht => hp.dvd_of_dvd_pow ht))
  have hv : dv p (3*e*f)=false := Bool.eq_false_iff.mpr (fun ht => h ((dvIff hp.ne_zero).mp ht))
  have hs : p ∈ pool := by
    rw [← eqPool,fullGrid,List.mem_flatMap]
    have hsum := hn.trans hn'
    rw [normxy] at hsum
    have small (k : ℕ) (hh : k^2 ≤ 17878) : k < 135 := by nlinarith
    refine ⟨p.re.natAbs,List.mem_range.mpr (small p.re.natAbs (by omega)),List.mem_filter.mpr ⟨?_,?_⟩⟩
    · refine List.mem_map.mpr ⟨p.im.natAbs,List.mem_range.mpr (small p.im.natAbs (by omega)),?_⟩
      simp [abs_of_pos hu0,abs_of_nonneg hv0]
    · simp only [skip,hu0,hh.not_ge,(hn.trans hn').not_gt,or_self,hd,decide_eq_false sk]
      decide
  obtain ⟨c,hc⟩ := hok p hs rfl
  simp only [hn.not_gt,decide_false,hv,Bool.false_or] at hc
  obtain ⟨r,hr,he⟩ := hit hp.ne_zero L F u hz (by rw [Nat.card_eq_fintype_card,hk,hq]) hu hx _ hc
  unfold extract at hr
  split at hr
  · contradiction
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨ht,hp'⟩ := List.mem_filter.mp ht
  have H : t=empty ∨ t ∈ entries l := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl|rfl|rfl <;> exact grab_ok _ _
  have ht' : t ∈ entries l := H.resolve_left (by
    rintro rfl
    have hh' : (1:G)=p := eq_of_beq hp'
    exact hp.not_isUnit (hh' ▸ isUnit_one))
  exact ⟨t,ht',eq_of_beq hp',he⟩

lemma onPool (e f : G) (l : Deck) (ps : List G) (ks : List ℕ)
    (h : visit e f l ps ks) : ∀ p ∈ ps, ∃ c, (decide (7*(e*f).norm.natAbs < p.norm.natAbs) ||
      dv p (3*e*f) || rootsOK p (e*f^2) (extract p l c)) = true := by
  induction ps generalizing ks with
  | nil => simp
  | cons x xs ih =>
    cases ks with
    | nil => simp [visit] at h
    | cons i is =>
      rw [visit,Bool.and_eq_true] at h
      intro p hp
      rcases List.mem_cons.mp hp with rfl|hp
      · exact ⟨i,h.1⟩
      · exact ih is h.2 p hp

end Cb
namespace Cb
open Ideal
lemma quadrant (p : G) (h : p ≠ 0) :
    ∃ q : G, span {q} = span {p} ∧ 0 < q.re ∧ 0 ≤ q.im := by
  have aux (x : G) (hx : IsUnit x) (h1 : 0 < (p*x).re) (h2 : 0 ≤ (p*x).im) :
      ∃ q : G, span {q} = span {p} ∧ 0 < q.re ∧ 0 ≤ q.im := by
    obtain ⟨u,rfl⟩ := hx
    exact ⟨_,span_singleton_eq_span_singleton.mpr (Associated.symm ⟨u,rfl⟩),h1,h2⟩
  have h0 : p.re ≠ 0 ∨ p.im ≠ 0 := not_and_or.mp (fun hz => h (Zsqrtd.ext hz.1 hz.2))
  have hj : IsUnit J := isUnit_iff_exists_inv.mpr ⟨-J,by decide⟩
  by_cases h1 : 0 < p.re ∧ 0 ≤ p.im
  · exact ⟨_,rfl,h1⟩
  by_cases h2 : p.re < 0 ∧ p.im ≤ 0
  · exact aux (-1) isUnit_one.neg (by simp;omega) (by simp;omega)
  by_cases h3 : 0 < p.im ∧ p.re ≤ 0
  · exact aux (-J) hj.neg (by simp [J];omega) (by simp [J];omega)
  exact aux J hj (by simp [J];omega) (by simp [J];omega)

set_option maxHeartbeats 1000000 in
lemma cover {e f : G} (sqf : Squarefree (e*f)) (r : G)
    (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs)
    (hn' : (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
      (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81)
    (l : Deck) (ks : List ℕ) (hm : 7*(e*f).norm.natAbs ≤ 17878)
    (test : visit e f (l) pool ks)
    (extra : ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → (∀ s ∈ entries l, cl (col φ s.1)=0) →
      (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨ cl (col φ (9,r))=0)
    (killAll : ∀ (K : Type) [Field K] [NumberField K] (φ : Cb e f →+* 𝓞 K),
      Function.Injective φ → ∀ s ∈ entries l, cl (col φ s.1)=0) : Short e f := by
  intro K _ _ φ hd hi hs P _ hN
  rw [← cl_eq]
  by_contra h
  obtain ⟨Q,hQ,hB⟩ := least h
  obtain ⟨p,hp,he⟩ := below φ hQ
  obtain ⟨q,hq,hu,hv⟩ := quadrant p hp.ne_zero
  have hnq : q ≠ 0 := by intro hz; rw [hz] at hu;exact lt_irrefl 0 hu
  have hpr := (span_singleton_prime hnq).mp (by rw [hq];exact (span_singleton_prime hp.ne_zero).mpr hp)
  have eq := hq.trans he
  have H := avoidThree φ hi hs hd hQ q hpr eq r hr ⟨hn,by
    rcases extra K φ hi (killAll K φ hi) with hh|hh
    · exact .inl hh
    · exact .inr ⟨by omega,hh⟩⟩
  have H' := avoidEF φ hi hs hd hQ q hpr eq sqf
  have hn : ¬ q ∣ 3*e*f := by rw [mul_assoc,hpr.dvd_mul];exact not_or.mpr ⟨H,H'⟩
  have hc : IsCoprime q (3*f) := hpr.coprime_iff_not_dvd.mpr
    (fun ht => hn (by rw [mul_right_comm];exact dvd_mul_of_dvd_left ht _))
  have hqN := (residue φ hi hs hd hQ q hpr eq).1.symm.le.trans (hB.trans hN)
  apply elimPrime φ hi hs hd hQ q hpr eq (entries l) hc (killAll K φ hi)
  exact findRoot hpr _ hqN hn l hm (fun k hk _ => onPool _ _ _ _ _ test k hk) hu hv
end Cb
namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]

lemma clAt (d : Deck) (φ : Cb e f →+* 𝓞 K) (h : ∀ s ∈ entries d, cl (col φ s.1)=0)
    (k : ℕ) : cl (col φ (readAt d k).1)=0 := by
  rcases grab_ok d k with he|he
  · rw [he]
    simpa [sound] using empty_ok φ 0 0
  · exact h _ he

lemma extra3 (d : Deck) (φ : Cb e f →+* 𝓞 K) (hi : Function.Injective φ)
    (h : ∀ s ∈ entries d, cl (col φ s.1)=0)
    (r : G) (x : Cb e f) (i j k : ℕ)
    (hh : row x [(9,r),(readAt d i).1,(readAt d j).1,(readAt d k).1]) :
    cl (col φ (9,r))=0 := by
  have ht := relation φ hi _ _ hh
  simpa only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,clAt d φ h,add_zero] using ht

lemma checkedClass (e f r : G) (d : Deck) (idx : List ℕ)
    (a b : ℕ × ℕ)
    (sq : Squarefree (e*f)) (hr : multiple 3 (e*f^2-r^3))
    (hn : 0 < (e*f^2-r^3).norm.natAbs) (hm : 7*(e*f).norm.natAbs ≤ 17878)
    (q : matrixOK e f d a b) (hs : Steps e f d 3 (d.2+1)) (ht : visit e f d pool idx)
    (hh : (e*f^2-r^3).norm.natAbs.gcd (729^2) < 81 ∨
      (e*f^2-r^3).norm.natAbs.gcd (729^2) ≤ 81 ∧
      ∃ (x : Cb e f) (i j k : ℕ), row x [(9,r),(readAt d i).1,(readAt d j).1,(readAt d k).1]) :
    Short e f := by
  apply cover sq r hr hn (hh.imp_right And.left) d idx hm ht _ (fun _ _ _ φ hi => kill φ hi d hs a b q)
  intro K _ _ φ hi h
  apply hh.imp_right
  rintro ⟨_,x,i,j,k,hx⟩
  exact extra3 d φ hi h r x i j k hx

end Cb
namespace Cb
open Ideal
variable {K : Type} [Field K] [NumberField K]
lemma fifthByOrd (I : Ideal (𝓞 K))
    (h : ∀ P : Ideal (𝓞 K), Prime P → 5 ∣ multiplicity P I) :
    ∃ J : Ideal (𝓞 K), J^5=I := by
  classical
  induction I using (measure (fun I : Ideal (𝓞 K) => absNorm I)).wf.induction with
  | h I ih =>
    by_cases h0 : I=0
    · exact ⟨0, by rw [h0,zero_pow (by decide : 5 ≠ 0)]⟩
    by_cases hu : IsUnit I
    · exact ⟨1, by rw [one_pow,Ideal.one_eq_top,Ideal.isUnit_iff.mp hu]⟩
    obtain ⟨P,hP',hPI⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
    have hP := hP'.prime
    have hp := multiplicity_pos_of_dvd hPI (.of_prime_left hP h0)
    obtain ⟨T,ht⟩ := pow_dvd_of_le_multiplicity (Nat.le_of_dvd hp (h P hP))
    have hn : P^5*T ≠ 0 := ht ▸ h0
    have hs : absNorm T < absNorm I := by
      have h1 : 1 < absNorm P := by
        have x : absNorm P ≠ 0 := absNorm_eq_zero_iff.not.mpr hP.ne_zero
        have y : absNorm P ≠ 1 := absNorm_eq_one_iff.not.mpr (Ideal.isUnit_iff.not.mp hP.not_isUnit)
        omega
      rw [ht,map_mul,map_pow]
      exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero
        (absNorm_eq_zero_iff.not.mpr (right_ne_zero_of_mul hn))) (one_lt_pow₀ h1 (by decide))
    obtain ⟨J,hJ⟩ := ih T hs (by
      intro Q hQ
      have a := h Q hQ
      rw [ht,multiplicity_mul hQ (.of_prime_left hQ hn),multiplicity_pow hQ] at a
      omega)
    exact ⟨P*J,by rw [mul_pow,hJ,← ht]⟩

abbrev prI (z : 𝓞 K) := span ({z} : Set (𝓞 K))
noncomputable abbrev ordI (P : Ideal (𝓞 K)) (z : 𝓞 K) := multiplicity P (prI z)
lemma memOrd (P : Ideal (𝓞 K)) (hp : Prime P) {z : 𝓞 K} (hz : z ≠ 0) (n : ℕ) :
    z ∈ P^n ↔ n ≤ ordI P z := by
  rw [← span_singleton_le_iff_mem,← Ideal.dvd_iff_le]
  exact (FiniteMultiplicity.of_prime_left hp (mt span_singleton_eq_bot.mp hz)).pow_dvd_iff_le_multiplicity

lemma ordSum (P : Ideal (𝓞 K)) (hp : Prime P) {x y t : 𝓞 K} (ht : t ≠ 0)
    (he : x*y=t^5) : ordI P x + ordI P y = 5 * ordI P t := by
  have h : prI x * prI y = prI t ^ 5 := by
    rw [prI,prI,prI,span_singleton_mul_span_singleton,span_singleton_pow,he]
  have hn : prI x * prI y ≠ 0 := by rw [h];exact pow_ne_zero _ (mt span_singleton_eq_bot.mp ht)
  unfold ordI
  rw [← multiplicity_mul hp (.of_prime_left hp hn),h,multiplicity_pow hp]

lemma ordAdd (P : Ideal (𝓞 K)) (hp : Prime P) {x y : 𝓞 K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ordI P (x*y) = ordI P x + ordI P y := by
  unfold ordI prI
  rw [← span_singleton_mul_span_singleton,multiplicity_mul hp (.of_prime_left hp
    (mul_ne_zero (mt span_singleton_eq_bot.mp hx) (mt span_singleton_eq_bot.mp hy)))]

lemma ordHigh (P : Ideal (𝓞 K)) (hp : Prime P) (x y t q a : 𝓞 K)
    (ht : t ≠ 0) (he : x*y=t^5) (hc : IsCoprime q t)
    (hy : y=x^2-3*a*x+3*q)
    (h : ordI P 3 ≤ ordI P x) : 5 ∣ ordI P x + ordI P 3 := by
  have eq := ordSum P hp ht he
  have h0 : x*y ≠ 0 := he.symm ▸ pow_ne_zero 5 ht
  have hx := left_ne_zero_of_mul h0
  have hn := right_ne_zero_of_mul h0
  let n := ordI P 3
  by_cases hh : ordI P x=0
  · omega
  have xm : x ∈ P := by simpa using (memOrd P hp hx 1).mpr (by omega)
  have tm : t ∈ P := ((isPrime_of_prime hp).pow_mem_iff_mem 5 (by decide)).mp
    (by rw [← he];exact P.mul_mem_right _ xm)
  have hq : q ∉ P := by
    intro hq
    obtain ⟨u,v,hv⟩ := hc
    exact (isPrime_of_prime hp).ne_top ((Ideal.eq_top_iff_one P).mpr
      (hv ▸ P.add_mem (P.mul_mem_left u hq) (P.mul_mem_left v tm)))
  have qn : q ≠ 0 := by intro hz; exact hq (hz.symm ▸ P.zero_mem)
  have h3 : (3:𝓞 K) ≠ 0 := by norm_num
  have hq0 : ordI P q=0 := multiplicity_eq_zero_of_not_dvd (by
    rw [Ideal.dvd_iff_le,prI,span_singleton_le_iff_mem];exact hq)
  have ho : ordI P (3*q) = n := by rw [ordAdd P hp h3 qn,hq0,add_zero]
  have hx' := (memOrd P hp hx n).mpr h
  have h3' := (memOrd P hp h3 n).mpr le_rfl
  have hh' : x^2-3*a*x ∈ P^(n+1) := by
    rw [pow_succ,sq]
    exact Ideal.sub_mem _ (Ideal.mul_mem_mul hx' xm) (Ideal.mul_mem_mul ((P^n).mul_mem_right a h3') xm)
  have hy0 : y ∈ P^n := by
    rw [hy]
    exact (P^n).add_mem ((Ideal.pow_le_pow_right (by omega : n ≤ n+1)) hh')
      ((memOrd P hp (mul_ne_zero h3 qn) n).mpr ho.ge)
  have hy1 : y ∉ P^(n+1) := by
    intro hm
    rw [hy] at hm
    have hv := (P^(n+1)).sub_mem hm hh'
    rw [add_sub_cancel_left] at hv
    have hl := (memOrd P hp (mul_ne_zero h3 qn) _).mp hv
    omega
  rw [memOrd P hp hn] at hy0 hy1
  change 5 ∣ ordI P x + n
  omega
end Cb

namespace Cb
open Ideal
variable {e f : G} {K : Type} [Field K] [NumberField K]

structure Legit (A W : Cb e f) (t : G) : Prop where
  nz : t ≠ 0
  norm : nm W=t^5
  prime : IsCoprime (quad W) t
  loc : ∀ (I : Ideal (Cb e f)), 3 ∈ I → (W ∈ I ↔ A ∈ I)

lemma locFrom {A W D : Cb e f} (hd : IsCoprime (nm D) 3)
    (h : 3 ∣ W - A*D) : ∀ I : Ideal (Cb e f), 3 ∈ I → (W ∈ I ↔ A ∈ I) := by
  intro I h3
  have ht := I.mem_of_dvd h h3
  constructor
  · intro hw
    have ha : A*D ∈ I := by simpa using I.sub_mem hw ht
    obtain ⟨u,v,hv⟩ := hd.map (base e f)
    rw [map_ofNat,← adj_id] at hv
    have hc : A = (A*D)*(adj D*u)+3*(v*A) := by linear_combination -A*hv
    rw [hc]
    exact I.add_mem (I.mul_mem_right _ ha) (I.mul_mem_right _ h3)
  · intro ha
    simpa using I.add_mem ht (I.mul_mem_right D ha)

lemma locOne {W : Cb e f} (hd : IsCoprime (nm W) 3) :
    ∀ I : Ideal (Cb e f), 3 ∈ I → (W ∈ I ↔ (1 : Cb e f) ∈ I) :=
  locFrom hd (by simp)

variable (φ : Cb e f →+* 𝓞 K) (S : Setup φ)
include S

lemma idNorm {A W : Cb e f} {t : G} (h : Legit A W t) :
    φ (base e f t) ≠ 0 ∧ φ W * φ (adj W) = φ (base e f t)^5 := by
  refine ⟨(map_ne_zero_iff _ S.inj).mpr (fun he => h.nz (congrArg Cb.x he)),?_⟩
  rw [← map_mul,adj_id,h.norm,map_pow,map_pow]

lemma high {A W : Cb e f} {t : G} (h : Legit A W t)
    (P : Ideal (𝓞 K)) (hp : Prime P) (hi : ordI P 3 ≤ ordI P (φ W)) :
    5 ∣ ordI P (φ W) + ordI P 3 := by
  obtain ⟨ht,he⟩ := idNorm φ S h
  apply ordHigh P hp _ _ _ (φ (base e f (quad W))) (φ (base e f W.x)) ht he
    ((h.prime.map (base e f)).map φ) _ hi
  rw [adjQuad,map_add,map_sub,map_pow,map_mul,map_mul (base e f),map_mul (base e f) 3,
    map_mul,map_mul,map_ofNat,map_ofNat]

set_option maxHeartbeats 600000 in
lemma principal {A W V : Cb e f} {t u : G} (h : Legit A W t) (h' : Legit A V u) :
    ∃ (i : Fin (rank K) → Fin 5) (y : 𝓞 K), φ W * φ (adj V) = ↑(digitProd K i) * y^5 := by
  obtain ⟨ht,he⟩ := idNorm φ S h
  obtain ⟨hu,hf⟩ := idNorm φ S h'
  have hw : φ W * φ (adj W) ≠ 0 := he.symm ▸ pow_ne_zero 5 ht
  have hv : φ V * φ (adj V) ≠ 0 := hf.symm ▸ pow_ne_zero 5 hu
  have step : ∀ P : Ideal (𝓞 K), Prime P → 5 ∣ ordI P (φ W * φ (adj V)) := by
    intro P hp
    have hm (n : ℕ) (hn : n ≤ ordI P 3) :
        n ≤ ordI P (φ W) ↔ n ≤ ordI P (φ V) := by
      have h3 : 3 ∈ comap φ (P^n) := by
        rw [mem_comap,map_ofNat,memOrd P hp (by norm_num : (3:𝓞 K) ≠ 0)]
        exact hn
      rw [← memOrd P hp (left_ne_zero_of_mul hw),← memOrd P hp (left_ne_zero_of_mul hv)]
      exact (h.loc _ h3).trans (h'.loc _ h3).symm
    rw [ordAdd P hp (left_ne_zero_of_mul hw) (right_ne_zero_of_mul hv)]
    have ht' := ordSum P hp hu hf
    by_cases hh : ordI P 3 ≤ ordI P (φ W)
    · have ha := high φ S h P hp hh
      have hb := high φ S h' P hp ((hm _ le_rfl).mp hh)
      omega
    · have hv' := (hm _ le_rfl).not.mp hh
      have h1 := (hm _ (le_of_not_ge hh)).mp le_rfl
      have h2 := (hm _ (le_of_not_ge hv')).mpr le_rfl
      omega
  obtain ⟨I,hI⟩ := fifthByOrd _ step
  have hp : (I^5).IsPrincipal := by rw [hI];exact ⟨_,rfl⟩
  obtain ⟨x,hx⟩ := Ideal.IsPrincipal.of_isPrincipal_pow_of_coprime S.class5 hp
  change I=span {x} at hx
  unfold prI at hI
  rw [hx,span_singleton_pow,span_singleton_eq_span_singleton] at hI
  obtain ⟨v,hv⟩ := hI
  obtain ⟨i,y,rfl⟩ := classCover S.tors v
  refine ⟨i,x*y,?_⟩
  rw [← hv,Units.val_mul,Units.val_pow_eq_pow_val]
  ring

end Cb

namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]
structure Rep (e f : G) where
  w : Cb e f
  t : G
  d : Cb e f
  inv : G
def picked (l : List (Rep e f)) (i : Fin 25) : Rep e f := l.getD i.val ⟨1,1,1,1⟩
def Arrives (A : Cb e f) (v : Rep e f) :=
  ∃ X : Cb e f, v.w*X^5 = base e f (3*v.t)^5*A

variable (φ : Cb e f →+* 𝓞 K) (S : Setup φ)
include S
set_option maxHeartbeats 150000 in
lemma collapse {A W D : Cb e f} {u : G} (v : Rep e f) (h : Legit A v.w v.t) (h' : Legit A D u)
    (i : Fin (rank K) → Fin 5) (x y : 𝓞 K)
    (hx : φ W * φ (adj D) = ↑(digitProd K i) * x^5)
    (hy : φ v.w * φ (adj D) = ↑(digitProd K i) * y^5) :
    Arrives W v := by
  obtain ⟨V,t,d,r⟩ := v
  change Legit A V t at h
  change φ V * φ (adj D) = ↑(digitProd K i) * y^5 at hy
  unfold Arrives
  dsimp only
  obtain ⟨nt,et⟩ := idNorm φ S h
  obtain ⟨nu,eu⟩ := idNorm φ S h'
  have nv : φ V * φ (adj V) ≠ 0 := et.symm ▸ pow_ne_zero 5 nt
  have nd : φ D * φ (adj D) ≠ 0 := eu.symm ▸ pow_ne_zero 5 nu
  have ny : y ≠ 0 := by
    intro hh
    rw [hh,zero_pow (by decide : 5 ≠ 0),mul_zero] at hy
    exact mul_ne_zero (left_ne_zero_of_mul nv) (right_ne_zero_of_mul nd) hy
  have H : φ V*x^5=φ W*y^5 := by
    apply mul_right_cancel₀ (right_ne_zero_of_mul nd)
    rw [mul_right_comm,hy,mul_right_comm (φ W),hx]
    ring
  have ht : (φ (base e f t)*x)^5=y^5*(φ W*φ (adj V)) := by
    rw [mul_pow,← et,mul_right_comm,H]
    ring
  obtain ⟨z,hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp
    (show y^5 ∣ (φ (base e f t)*x)^5 from ⟨_,ht⟩)
  rw [hz,mul_pow] at ht
  have he := mul_left_cancel₀ (pow_ne_zero 5 ny) ht
  obtain ⟨X,hX⟩ := S.index3 z
  refine ⟨X,S.inj ?_⟩
  rw [map_mul,map_pow,hX,mul_pow,he,map_mul,map_pow,map_mul (base _ _),map_mul,
    map_ofNat,map_ofNat,mul_pow,← et]
  ring

lemma atMost {A : Cb e f} (l : List (Rep e f))
    (okL : ∀ i, Legit A (picked l i).w (picked l i).t)
    (s : Fin 25 → Fin (rank K) → Fin 5)
    (y : Fin 25 → 𝓞 K)
    (hy : ∀ i, φ (picked l i).w * φ (adj (picked l 0).w) = ↑(digitProd K (s i)) * y i ^ 5)
    (sep : ∀ i j, Arrives (picked l i).w (picked l j) → i=j) : Function.Injective s := by
  intro i j he
  have hh := hy i
  rw [he] at hh
  exact sep i j (collapse φ S (W:=(picked l i).w) (picked l j) (okL j) (okL 0) (s j) (y i) (y j) hh (hy j))

set_option maxHeartbeats 250000 in
lemma matchRep {A W : Cb e f} {b : G} (h : Legit A W b) (l : List (Rep e f))
    (okL : ∀ i, Legit A (picked l i).w (picked l i).t)
    (sep : ∀ i j, Arrives (picked l i).w (picked l j) → i=j) :
    ∃ i, Arrives W (picked l i) := by
  classical
  choose s y hy using fun i => principal φ S (okL i) (okL 0)
  have hi := atMost φ S l okL s y hy sep
  have card : Fintype.card (Fin 25) = Fintype.card (Fin (rank K) → Fin 5) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,S.rank2]
    rfl
  obtain ⟨r,x,hx⟩ := principal φ S h (okL 0)
  obtain ⟨i,rfl⟩ := (Fintype.bijective_iff_injective_and_card s).mpr ⟨hi,card⟩ |>.2 r
  exact ⟨i,collapse φ S (W:=W) (picked l i) (okL i) (okL 0) _ x (y i) hx (hy i)⟩
end Cb

namespace Cb
variable {e f : G} {p q : ℕ}
structure Place (p : ℕ) where
  i : ZMod p
  u : ZMod p
  v : ZMod p

def evG (h : Place p) (x : G) : ZMod p := x.re+x.im*h.i
def valP (h : Place p) (X : Cb e f) := evG h X.x + evG h X.y*h.u + evG h X.z*h.v
def fine (e f : G) (h : Place p) :=
  p.Prime ∧ p=5*(p/5)+1 ∧ h.i*h.i = -1 ∧
  h.u*h.u = evG h f*h.v ∧ h.u*h.v = evG h e*evG h f ∧ h.v*h.v = evG h e*h.u
def mark (h : Place p) (X : Cb e f) := (valP h X)^(p/5)

lemma tagEq (h : Place p) (hf : fine e f h) (A : Cb e f) (v : Rep e f)
    (na : valP h A ≠ 0) (ht : evG h (3*v.t) ≠ 0) (he : Arrives A v) :
    mark h A = mark h v.w := by
  let _ : Fact p.Prime := ⟨hf.1⟩
  obtain ⟨_,hp,h1,h2,h3,h4⟩ := hf
  let F : G →+* ZMod p := Zsqrtd.lift (d := -1) ⟨h.i,by rw [h1,Int.cast_neg,Int.cast_one]⟩
  let H := evalAt (e:=e) (f:=f) F h.u h.v h2 h3 h4
  obtain ⟨X,hX⟩ := he
  have hx := congrArg H hX
  rw [map_mul,map_pow,map_mul,map_pow] at hx
  have hs : H (base e f (3*v.t)) = evG h (3*v.t) := by
    change F _ + F 0*h.u + F 0*h.v = F _
    rw [map_zero,zero_mul,zero_mul,add_zero,add_zero]
    rfl
  rw [hs] at hx
  have h0 : H A ≠ 0 := na
  have nn : H X ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 5 ≠ 0),mul_zero] at hx
    exact mul_ne_zero (pow_ne_zero 5 ht) h0 hx.symm
  have key (z : ZMod p) (hn : z ≠ 0) : (z^5)^(p/5)=1 := by
    rw [← pow_mul,show 5*(p/5)=p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hn
  change (H A)^(p/5)=(H v.w)^(p/5)
  have E := congrArg (fun z => z^(p/5)) hx
  rw [mul_pow,mul_pow,key _ nn,key _ ht,mul_one,one_mul] at E
  exact E.symm

abbrev apart (l : List (Rep e f)) (s : Place p) (t : Place q) :=
  ∀ i j : Fin 25, mark s (picked l i).w = mark s (picked l j).w →
    mark t (picked l i).w = mark t (picked l j).w → i=j

abbrev tags (l : List (Rep e f)) (s : Place p) :=
  ∀ i : Fin 25, valP s (picked l i).w ≠ 0 ∧ evG s (3*(picked l i).t) ≠ 0
lemma injectTags (l : List (Rep e f)) (s : Place p) (t : Place q)
    (hs : fine e f s) (ht : fine e f t) (us : tags l s) (ut : tags l t) (a : apart l s t)
    (i j : Fin 25) (h : Arrives (picked l i).w (picked l j)) : i=j :=
  a _ _ (tagEq s hs _ _ (us i).1 (us j).2 h) (tagEq t ht _ _ (ut i).1 (ut j).2 h)
end Cb

namespace Cb
variable {e f : G} {K : Type} [Field K] [NumberField K]
abbrev passesRep (A : Cb e f) (v : Rep e f) :=
  v.t ≠ 0 ∧ nm v.w=v.t^5 ∧ dv v.t (v.inv*quad v.w-1) ∧
  (nm v.d).norm.natAbs.Coprime 9 ∧
  multiple 3 (v.w-A*v.d).x ∧ multiple 3 (v.w-A*v.d).y ∧ multiple 3 (v.w-A*v.d).z

lemma certRep (A : Cb e f) (v : Rep e f) (h : passesRep A v) : Legit A v.w v.t := by
  obtain ⟨ht,hn,hp,hd,hx,hy,hz⟩ := h
  obtain ⟨u,hu⟩ := dvd_of _ _ ht hp
  have hcp : IsCoprime (quad v.w) v.t := ⟨v.inv,-u,by linear_combination hu⟩
  refine ⟨ht,hn,hcp,locFrom (D:=v.d) (cp hd) ?_⟩
  obtain ⟨x,hx⟩ := (mult _ _).mpr hx
  obtain ⟨y,hy⟩ := (mult _ _).mpr hy
  obtain ⟨z,hz⟩ := (mult _ _).mpr hz
  norm_num at hx hy hz
  refine ⟨⟨x,y,z⟩,?_⟩
  rw [show (3:Cb e f)=base e f 3 by rw [map_ofNat]]
  change _ = (⟨3,0,0⟩ : Cb e f)*⟨x,y,z⟩
  apply Cb.eq <;> simp only [times,zero_mul,mul_zero,add_zero] <;> assumption

abbrev prepared (A : Cb e f) (c k : G) (v : Rep e f) :=
  passesRep A v ∧ ready left c k (3*v.t) e f ∧ ready right c k (3*v.t) e f

def Exits (A : Cb e f) (c k : G) := ∃ (a b : G), IsCoprime a c ∧ a^3+b^5=c^19 ∧
    ‖(a:ℂ)‖ < 5000000000000000 ∧ Legit A (obj e f a k) (-b)

lemma selectedRep (a b c k d : G) (V : Cb e f) (ha : IsCoprime a c)
    (he : a^3+b^5=c^19) (hsz : ‖(a:ℂ)‖ < 5000000000000000)
    (h1 : ready left c k d e f) (h2 : ready right c k d e f)
    (h : (test left c k V && test right c k V) = true → Reject c k d V)
    (hx : ∃ X : Cb e f, V*X^5 = base e f d^5*obj e f a k) : False := by
  obtain ⟨X,hX⟩ := hx
  have hl := select left a b c k d V X h1 ha he hX
  have hr := select right a b c k d V X h2 ha he hX
  exact h (Bool.and_eq_true_iff.mpr ⟨hl,hr⟩) a X ha hsz hX

lemma noExit (φ : Cb e f →+* 𝓞 K) (S : Setup φ) (A : Cb e f) (c k : G)
    (l : List (Rep e f)) (L : List ℕ)
    (sep : ∀ i j, Arrives (picked l i).w (picked l j) → i=j)
    (r : ∀ i, prepared A c k (picked l i))
    (j : ∀ i : Fin 25, (test left c k (picked l i).w && test right c k (picked l i).w) = true →
      i.val ∈ L)
    (h : ∀ i : Fin 25, i.val ∈ L → Reject c k (3*(picked l i).t) (picked l i).w) :
    ¬ Exits A c k := by
  rintro ⟨a,b,ha,he,hsz,v⟩
  obtain ⟨i,hv⟩ := matchRep φ S v l (fun i => certRep A (picked l i) (r i).1) sep
  exact selectedRep a b c k (3*(picked l i).t) (picked l i).w ha he hsz (r i).2.1 (r i).2.2 (fun ht => h i (j i ht)) hv

lemma splitCase (c h r : G) (hc : c = e*f^2*h^3) (hn : c.norm.natAbs ≤ 2554)
    (hr : multiple 3 (c^19-r^3))
    (normal : ¬Exits (1:Cb e f) c (c^6*h))
    (other : (3:G) ∣ c ∨ ¬multiple 9 (c^19-r^3) ∨
      ¬Exits (obj e f r (c^6*h)) c (c^6*h)) : ¬ bad c := by
  rintro ⟨a,b,hb,hb',ha,hbc,eq⟩
  have nz : b ≠ 0 := by intro he; simp [he] at hb
  have ab : IsCoprime a b := by
    apply (IsCoprime.pow_right_iff (by decide : 0 < 5)).mp
    have ht : IsCoprime a (c^19) := ha.pow_right
    rw [← eq,add_comm,show a^3=a*a^2 by ring] at ht
    exact ht.of_add_mul_left_right
  let W := obj e f a (c^6*h)
  have norm : nm W = (-b)^5 := by rw [show (-b)^5= -(b^5) by ring];exact factor _ _ _ _ hc eq
  have cop : IsCoprime (quad W) (-b) := by
    simp only [quad,W,obj,mul_zero,sub_zero]
    exact ab.pow_left.neg_right
  have sz := (height _ _ _ hb' hn eq).1
  by_cases h3 : (3:G) ∣ b
  · rcases other with h0 | h0 | h0
    · exact prime3.not_isUnit (hbc.isUnit_of_dvd' h3 h0)
    · exact (prime3.coprime_iff_not_dvd.mp (skip3 _ _ _ _ eq hr h0).symm) h3
    · refine h0 ⟨a,b,ha,eq,sz,neg_ne_zero.mpr nz,norm,cop,?_⟩
      obtain ⟨z,hz⟩ := mod3 _ _ _ _ eq h3 hr
      apply locFrom (D:=1)
      · simp [nm,z1]
        exact ⟨1,0,by simp⟩
      · rw [mul_one,hz]
        refine ⟨base e f z,?_⟩
        rw [show (3:Cb e f)=base e f 3 by rw [map_ofNat],← map_mul]
        have hs (x : G) : base e f x = ⟨x,0,0⟩ := rfl
        apply Cb.eq <;> simp [sub_eq_add_neg,obj,plus,opp,hs]
  · refine normal ⟨a,b,ha,eq,sz,neg_ne_zero.mpr nz,norm,cop,locOne ?_⟩
    change IsCoprime (nm W) 3
    rw [norm]
    exact (prime3.coprime_iff_not_dvd.mpr h3).symm.neg_left.pow_left
end Cb

namespace Cb
variable {e f : G}

def Fy (e f x y z : G) :=
  5*x^4*y + (e*z)^3*f*z^2 +
    5*(e*z)*z*(2*x^3+2*e*f^2*y^3+4*e*f*x*y*z) +
    5*(e*f*y)*y*(f*x*y^2+6*x^2*z)

set_option maxHeartbeats 1300000 in
lemma fifthCoord (X : Cb e f) :
    (X^5).y=Fy e f X.x X.y X.z ∧ (X^5).z=Fy f e X.x X.z X.y ∧
    (5:G) ∣ (X^5).x-X.x^5 := by
  let x := X.x
  let y := X.y
  let z := X.z
  refine ⟨?_,?_,e^3*f^2*y*z^4+e^2*f^3*y^4*z+6*e^2*f^2*x*y^2*z^2+
    2*e^2*f*x^2*z^3+2*e*f^2*x^2*y^3+4*e*f*x^3*y*z,?_⟩ <;>
    simp only [Fy,x,y,z,pow_succ,pow_zero,times,z1] <;> ring

lemma step5 {p q : G} (hp : Prime p) (h : (5:G)=p*q) (hq : IsCoprime q p)
    (a b x y z : G) (n : ℕ) (hx : IsCoprime x p) (hy : p^n ∣ y) (hz : p^n ∣ z)
    (ha : p ∣ a*z) (hb : p ∣ a*b*y) (hv : p^(n+2) ∣ Fy a b x y z) : p^(n+1) ∣ y := by
  have hu : p ∣ (5:G) := ⟨q,h⟩
  have h1 : p^(n+2) ∣ (a*z)^3*b*z^2 := by
    rw [pow_add, mul_comm ((a*z)^3*b),sq z]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hz _) (dvd_mul_of_dvd_left
      (dvd_trans (pow_dvd_pow_of_dvd ha 2) (pow_dvd_pow _ (by decide : 2 ≤ 3))) _)
  have h2 (r s t : G) (hr : p ∣ r) (hs : p^n ∣ s) :
      p^(n+2) ∣ 5*r*s*t := by
    rw [pow_add,mul_comm (p^n),sq p]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul hu hr) hs) _
  unfold Fy at hv
  have hm := (dvd_add_left (h2 _ _ _ hb hy)).mp hv
  have hl := (dvd_add_left (h2 _ _ _ ha hz)).mp hm
  have hk := (dvd_add_left h1).mp hl
  rw [show n+2=n+1+1 by omega,pow_succ',h,mul_assoc,mul_assoc] at hk
  have ht : p^(n+1) ∣ (q*x^4)*y := by
    rw [mul_assoc]
    exact (mul_dvd_mul_iff_left hp.ne_zero).mp hk
  exact (hq.mul_left hx.pow_left).symm.pow_left.dvd_of_dvd_mul_left ht

def lost (e f M m : G) :=
  ∀ Z : Cb e f, IsCoprime (Z^5).x M → M ∣ (Z^5).y → M ∣ (Z^5).z →
    m ∣ Z.y ∧ m ∣ Z.z

lemma lost5 {p q : G} (hp : Prime p) (h : (5:G)=p*q) (hq : IsCoprime q p)
    (init : ∀ X : Cb e f, p^2 ∣ (X^5).y → p^2 ∣ (X^5).z →
      p ∣ X.y ∧ p ∣ X.z ∨ p ∣ e*f)
    (n : ℕ) : lost e f (p^(n+1)) (p^n) := by
  induction n with
  | zero => intro X _ _ _;simp
  | succ n ih =>
    intro X hc hy hz
    have ps : p^(n+1) ∣ p^(n+1+1) := pow_dvd_pow p (by omega)
    obtain ⟨ha,hb⟩ := ih X (hc.of_isCoprime_of_dvd_right ps) (ps.trans hy) (ps.trans hz)
    have hp' : p ∣ p^(n+1+1) := dvd_pow_self _ (by omega)
    have hcp := hc.of_isCoprime_of_dvd_right hp'
    have hx : IsCoprime X.x p := by
      apply IsCoprime.symm
      apply hp.coprime_iff_not_dvd.mpr
      intro hx
      have hh := dvd_add (dvd_trans (show p ∣ (5:G) from ⟨_,h⟩) (fifthCoord X).2.2)
        (dvd_pow hx (by decide : (5:ℕ) ≠ 0))
      rw [sub_add_cancel] at hh
      exact (hp.coprime_iff_not_dvd.mp hcp.symm) hh
    have h2 : p^2 ∣ p^(n+1+1) := pow_dvd_pow p (by omega)
    have tr := init X (h2.trans hy) (h2.trans hz)
    rw [(fifthCoord X).1] at hy
    rw [(fifthCoord X).2.1] at hz
    have stepY := step5 hp h hq e f _ _ _ n hx ha hb
    have stepZ := step5 hp h hq f e _ _ _ n hx hb ha
    rcases tr with ⟨u,v⟩ | w
    · exact ⟨stepY (dvd_mul_of_dvd_right v _) (dvd_mul_of_dvd_right u _) hy,
        stepZ (dvd_mul_of_dvd_right u _) (dvd_mul_of_dvd_right v _) hz⟩
    have y2 (h0 : p ∣ e*X.z) := stepY h0 (dvd_mul_of_dvd_left w _) hy
    rw [mul_comm e f] at w
    have z2 (h0 : p ∣ f*X.y) := stepZ h0 (dvd_mul_of_dvd_left w _) hz
    have h3 : p ∣ p^(n+1) := dvd_pow_self _ (by omega)
    rcases hp.dvd_mul.mp w with hf|he
    · have h4 := z2 (dvd_mul_of_dvd_left hf _)
      exact ⟨y2 (dvd_mul_of_dvd_right (h3.trans h4) _),h4⟩
    · have h4 := y2 (dvd_mul_of_dvd_left he _)
      exact ⟨h4,z2 (dvd_mul_of_dvd_right (h3.trans h4) _)⟩
end Cb
namespace Cb
variable {e f : G}

lemma init5 (x : G) (p : G) (hp : p = ⟨2,1⟩) :
    let F : G →+* ZMod 5 := Zsqrtd.lift (d := -1) ⟨-2,by decide⟩
    F x = 0 ↔ p ∣ x := by
  subst p
  intro F
  constructor
  · intro h
    have h0 : ((x.re - 2*x.im : ℤ) : ZMod 5) = 0 := by
      change (x.re:ZMod 5)+x.im*(-2)=0 at h
      push_cast
      linear_combination h
    obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp h0
    refine ⟨⟨x.im+2*u,-u⟩,?_⟩
    apply Zsqrtd.ext <;> simp
    omega
  · rintro ⟨w,rfl⟩
    rw [map_mul,show F ⟨2,1⟩=0 by decide,zero_mul]

lemma special5 (e f : G) (X : Cb e f)
    (hy : (⟨2,1⟩:G)^2 ∣ (X^5).y) (hz : (⟨2,1⟩:G)^2 ∣ (X^5).z) :
    ((⟨2,1⟩:G) ∣ X.y ∧ (⟨2,1⟩:G) ∣ X.z) ∨ (⟨2,1⟩:G) ∣ e*f := by
  let F : G →+* ZMod 5 := Zsqrtd.lift (d := -1) ⟨-2,by decide⟩
  have ker (x : G) : F x = 0 ↔ (⟨2,1⟩:G) ∣ x := init5 x _ rfl
  rw [← ker,← ker,← ker,map_mul]
  by_cases hm : F e*F f = 0
  · exact .inr hm
  let L := lift e f F
  have ha : (⟨2,1⟩:G) ∣ (⟨2,1⟩:G)^2 := dvd_pow_self _ (by decide)
  have H : L X ^ 5 = base (F e) (F f) (F (X^5).x) := by
    rw [← map_pow]
    exact Cb.eq rfl ((ker _).mpr (ha.trans hy)) ((ker _).mpr (ha.trans hz))
  have H' : L X = base (F e) (F f) ((F (X^5).x)^5) := by
    rw [map_pow,← H,← pow_mul,frob,ite_eq_right hm]
  exact .inl ⟨congrArg Cb.y H',congrArg Cb.z H'⟩

lemma loses {M : G} (h : ok M e f) : lost e f M M := by
  intro Z he hy hz
  have hh : lift e f (proj M) Z ^ 5 = base _ _ (proj M (Z^5).x) := by
    rw [← map_pow]
    exact Cb.eq rfl ((pzero M _).mpr hy) ((pzero M _).mpr hz)
  obtain ⟨x,hx⟩ := h _ _ (punit he) hh
  exact ⟨(pzero _ _).mp (congrArg Cb.y hx),(pzero _ _).mp (congrArg Cb.z hx)⟩

lemma losses {M m N n : G} (h : lost e f M m) (g : lost e f N n) (cp : IsCoprime m n) :
    lost e f (M*N) (m*n) := by
  intro Z he hy hz
  obtain ⟨a,b⟩ := h Z he.of_mul_right_left ((dvd_mul_right _ _).trans hy) ((dvd_mul_right _ _).trans hz)
  obtain ⟨c,d⟩ := g Z he.of_mul_right_right ((dvd_mul_left _ _).trans hy) ((dvd_mul_left _ _).trans hz)
  exact ⟨cp.mul_dvd a c,cp.mul_dvd b d⟩

end Cb
namespace Cb
variable {M m e f : G}
lemma fromProj (z : G) (h : IsUnit (proj M z)) : IsCoprime z M := by
  obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective u
  change proj M z * proj M v = 1 at hu
  have ht : M ∣ z*v-1 := (pzero M _).mp (by rw [map_sub,map_mul,map_one,hu,sub_self])
  obtain ⟨x,hx⟩ := ht
  exact ⟨v,-x,by linear_combination hx⟩

set_option maxHeartbeats 700000 in
lemma direction (H : lost e f M m) (hm : m ∣ M)
    (X Y V : Cb e f) (a b : G)
    (ha : IsCoprime a M) (hb : IsCoprime b M)
    (h : lift e f (proj M) (V*X^5) = base _ _ (proj M a))
    (h' : lift e f (proj M) (V*Y^5) = base _ _ (proj M b)) :
    onLine m (asVec Y) (asVec X) := by
  let L := lift e f (proj M)
  let B := base (proj M e) (proj M f)
  obtain ⟨s,t,hs⟩ := hb
  have inv : proj M b * proj M s = 1 := by
    have ht := congrArg (proj M) hs
    rw [map_add,map_mul,map_mul,(pzero _ _).mpr dvd_rfl,mul_zero,add_zero,map_one,mul_comm] at ht
    exact ht
  let W := V*Y^4*base e f s
  let Z := X*W
  have hi : L Y * L W = 1 := by
    rw [← map_mul, show Y*W=V*Y^5*base e f s by unfold W;ring,map_mul]
    change L (V*Y^5)*lift e f (proj M) (base e f s)=1
    rw [liftBase,show L (V*Y^5) = B (proj M b) from h',← map_mul,inv,map_one]
  have he : L (Z^5) = B (proj M a * proj M s) := by
    have hV : L V * B (proj M s) = L W ^ 5 := by
      calc
        _ = L V * B (proj M s) * (L Y * L W)^5 := by rw [hi,one_pow,mul_one]
        _ = L (V*Y^5) * B (proj M s) * L W^5 := by rw [map_mul L V,map_pow L Y];ring
        _ = _ := by rw [show L (V*Y^5)=B (proj M b) from h',← map_mul,inv,map_one,one_mul]
    unfold Z
    rw [map_pow,map_mul,mul_pow,← hV,← mul_assoc,mul_comm (L X^5),← map_pow,← map_mul,
      show L (V*X^5)=B (proj M a) from h,← map_mul]
  have hu : IsUnit (proj M (Z^5).x) := by
    have ht : proj M (Z^5).x = proj M a * proj M s := congrArg Cb.x he
    rw [ht]
    exact (punit ha).mul (isUnit_iff_exists_inv.mpr ⟨proj M b,(mul_comm _ _).trans inv⟩)
  obtain ⟨hy,hz⟩ := H Z (fromProj _ hu) ((pzero M _).mp (congrArg Cb.y he))
    ((pzero M _).mp (congrArg Cb.z he))
  have he' : L (X-Y*Z) = 0 := by
    unfold Z
    rw [map_sub,map_mul,map_mul,mul_left_comm,hi,mul_one,sub_self]
  have hh : M ∣ (X-Y*Z).x ∧ M ∣ (X-Y*Z).y ∧ M ∣ (X-Y*Z).z :=
    ⟨(pzero M _).mp (congrArg Cb.x he'),(pzero M _).mp (congrArg Cb.y he'),
      (pzero M _).mp (congrArg Cb.z he')⟩
  simp only [sub_eq_add_neg,plus,opp,times] at hh
  simp only [← sub_eq_add_neg] at hh
  refine ⟨Z.x,?_,?_,?_⟩
  · change m ∣ X.x-Y.x*Z.x
    rw [← sub_add_cancel (X.x-Y.x*Z.x) (e*f*(Y.y*Z.z+Y.z*Z.y)),sub_sub]
    exact dvd_add (hm.trans hh.1) (dvd_mul_of_dvd_right (dvd_add (dvd_mul_of_dvd_right hz _)
      (dvd_mul_of_dvd_right hy _)) _)
  · have hd := dvd_add (hm.trans hh.2.1) (dvd_add (dvd_mul_of_dvd_right hy Y.x)
      (dvd_mul_of_dvd_right hz (e*Y.z)))
    convert hd using 1
    simp only [asVec]
    ring
  · have hd := dvd_add (hm.trans hh.2.2) (dvd_add (dvd_mul_of_dvd_right hz Y.x)
      (dvd_mul_of_dvd_right hy (f*Y.y)))
    convert hd using 1
    simp only [asVec]
    ring
end Cb
namespace Cb
variable {e f : G}

lemma normProduct (A B : Cb e f) : nm (A*B)=nm A*nm B := by
  have h : base e f (nm (A*B))=base e f (nm A*nm B) := by
    rw [map_mul,← adj_id,← adj_id,← adj_id,adjProd]
    ring
  exact congrArg Cb.x h

lemma normPower (A : Cb e f) (n : ℕ) : nm (A^n)=(nm A)^n := by
  induction n with
  | zero => simp [nm,z1]
  | succ n ih => rw [pow_succ,normProduct,ih,pow_succ]

lemma offThree (g : G) (h : e=3*g) (hf : f=1) (hg : IsCoprime (3:G) g)
    (X : Cb e f) (hn : (3:G)^3 ∣ nm X) : ∃ Y, X=base e f 3*Y := by
  subst e f
  obtain ⟨x,y,z⟩ := X
  obtain ⟨t,ht⟩ := hn
  simp only [nm,mul_one,one_mul] at ht
  obtain ⟨u,rfl⟩ := prime3.dvd_of_dvd_pow (show (3:G) ∣ x^3 from
    ⟨9*t-g*(y^3+3*g*z^3-3*x*y*z),by linear_combination ht⟩)
  obtain ⟨v,rfl⟩ := prime3.dvd_of_dvd_pow (hg.dvd_of_dvd_mul_left (show (3:G) ∣ g*y^3 from
    ⟨3*t-3*u^3-g*(g*z^3-3*u*y*z),by
      apply mul_left_cancel₀ prime3.ne_zero
      linear_combination ht⟩))
  obtain ⟨w,rfl⟩ := prime3.dvd_of_dvd_pow (hg.pow_right.dvd_of_dvd_mul_left
    (show (3:G) ∣ g^2*z^3 from ⟨t-u^3-3*g*v^3+3*g*u*v*z,by
      apply mul_left_cancel₀ (pow_ne_zero 2 prime3.ne_zero)
      linear_combination ht⟩))
  exact ⟨⟨u,v,w⟩,by apply Cb.eq <;> simp [base,times]⟩

set_option maxHeartbeats 500000 in
lemma loseThree (c k t : G) (V : Cb e f) (g : G) (h : e=3*g) (hf : f=1)
    (hg : IsCoprime (3:G) g) (hv : nm V=t^5) (ht : t ≠ 0) (r : Reject c k t V) :
    Reject c k (3*t) V := by
  intro a X ha hs he
  have hn := congrArg nm he
  rw [normProduct,normProduct,normPower,normPower,hv] at hn
  have hm (x : G) : nm (base e f x)=x^3 := by
    change nm (⟨x,0,0⟩ : Cb e f) = _
    simp [nm]
  rw [hm,mul_pow,mul_pow] at hn
  have h3 : (3:G)^3 ∣ nm X := by
    apply (IsIntegrallyClosed.pow_dvd_pow_iff (by decide : (5:ℕ) ≠ 0)).mp
    refine ⟨(t^2)^5*nm (obj e f a k),?_⟩
    apply mul_left_cancel₀ (pow_ne_zero 5 ht)
    rw [hn];ring
  obtain ⟨Y,hY⟩ := offThree g h hf hg X h3
  apply r a Y ha hs
  have H : base e f (3^5)*(V*Y^5)=base e f (3^5)*(base e f t^5*obj e f a k) := by
    rw [hY,mul_pow,map_mul (base e f),mul_pow] at he
    rw [map_pow];linear_combination he
  have zz (x : G) : base e f x = ⟨x,0,0⟩ := rfl
  rw [zz (3^5)] at H
  apply Cb.eq
  · have hh := congrArg Cb.x H
    simp only [times,zero_mul,add_zero,mul_zero] at hh
    exact mul_left_cancel₀ (pow_ne_zero 5 prime3.ne_zero) hh
  · have hh := congrArg Cb.y H
    simp only [times,zero_mul,add_zero,mul_zero] at hh
    exact mul_left_cancel₀ (pow_ne_zero 5 prime3.ne_zero) hh
  · have hh := congrArg Cb.z H
    simp only [times,zero_mul,add_zero,mul_zero] at hh
    exact mul_left_cancel₀ (pow_ne_zero 5 prime3.ne_zero) hh
end Cb
namespace Cb
variable {e f : G}
lemma rejectLarge (c k d M m : G) (V Y : Cb e f) (B : ℤ)
    (shape : Shape e f) (hk : k.norm < 30000000000^2) (hk' : k ≠ 0)
    (hd : d ≠ 0) (hc : M ∣ c^20) (hm : M ∣ k) (ho : lost e f M m) (hM : m ∣ M)
    (hc' : IsCoprime d M) (hb : IsCoprime (V*Y^5).x M)
    (hy : M ∣ (V*Y^5).y) (hz : M ∣ (V*Y^5).z)
    (hV : Y.y = 0 → V.y = 0) (hf : fit V d B)
    (cut : excluded m (asVec Y) B) : Reject c k d V := by
  intro a X ha hsize he
  have hw : ‖(k:ℂ)‖ < 30000000000 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [sqG]
    exact_mod_cast hk
  have hX := evalSize X V a k d B he hf shape hsize hw
  have hx : lift e f (proj M) (V*X^5) = base _ _ (proj M (d^5 * a)) := by
    rw [he,map_mul,map_pow,liftBase,map_mul (proj M),map_pow,map_mul (base _ _),
      map_pow]
    congr 1
    change (⟨proj M a,proj M (-k),proj M 0⟩ : Cb (proj M e) (proj M f)) = ⟨proj M a,0,0⟩
    rw [map_neg,map_zero,(pzero _ _).mpr hm,neg_zero]
  have hY : lift e f (proj M) (V*Y^5) = base _ _ (proj M (V*Y^5).x) := by
    apply Cb.eq
    · rfl
    · exact (pzero _ _).mpr hy
    · exact (pzero _ _).mpr hz
  have h1 : IsCoprime (d^5*a) M := IsCoprime.mul_left hc'.pow_left
    (ha.pow_right.of_isCoprime_of_dvd_right hc)
  obtain ⟨h2,h3,h4⟩ := cut _ hX (direction ho hM _ _ _ _ _ h1 hb hx hY)
  change X.y=0 at h2
  change X.z=0 at h3
  have ex : X = base e f X.x := Cb.eq rfl h2 h3
  have hh := congrArg Cb.y he
  rw [ex,← map_pow,← map_pow] at hh
  change (V * (⟨X.x^5,0,0⟩ : Cb e f)).y =
    ((⟨d^5,0,0⟩ : Cb e f) * ⟨a,-k,0⟩).y at hh
  have nz : d^5 * -k ≠ 0 := mul_ne_zero (pow_ne_zero _ hd) (neg_ne_zero.mpr hk')
  apply nz
  simp only [times,zero_mul,mul_zero,zero_add,add_zero] at hh
  rw [← hh]
  rcases h4 with h4|h4
  · change X.x=0 at h4
    simp [h4]
  · rw [hV h4,zero_mul]
end Cb
namespace Cb
lemma fromPrime {x : G} (hx : x.norm.natAbs.Prime) : Prime x := by
  apply Irreducible.prime
  refine ⟨fun h => hx.ne_one (Zsqrtd.norm_eq_one_iff.mpr h),?_⟩
  intro a b he
  have h : x.norm.natAbs = a.norm.natAbs*b.norm.natAbs := by rw [he,Zsqrtd.norm_mul,Int.natAbs_mul]
  rw [← Zsqrtd.norm_eq_one_iff,← Zsqrtd.norm_eq_one_iff]
  rcases hx.eq_one_or_self_of_dvd a.norm.natAbs ⟨_,h⟩ with h1|h1
  · exact .inl h1
  · rw [h1] at h
    exact .inr (Nat.eq_of_mul_eq_mul_left hx.pos (by rw [← h,mul_one]))


lemma divCert {x y : G} (h : x ≠ 0 ∧ dv x y) : x ∣ y := dvd_of _ _ h.1 h.2
lemma cpCert {x y : G} (z : G) (h : y ≠ 0 ∧ dv y (z*x-1)) : IsCoprime x y := by
  obtain ⟨t,ht⟩ := divCert h
  exact ⟨z,-t,by linear_combination ht⟩
lemma fixLost {M m e f : G} (a b : G) (ha : M=a) (hb : m=b)
    (h : lost e f a b) : lost e f M m := ha.symm ▸ hb.symm ▸ h

end Cb
end NT
