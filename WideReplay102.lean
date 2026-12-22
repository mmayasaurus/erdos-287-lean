module

public import LucasHalf
public import WideReplay84

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw84 : intervalExcluded (runQ 95354789 163 1) 5574447210033710837791865049846458568142972009348396482555 :=
  replay_one 95354789 163 1 3 2 9765 191 6 5574447210033710837791865049846458568142972009348396482555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 95354789 (runP 95354789 163) 3 191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 95354789 163) (runQ 95354789 163 1) 2 191 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain84 : intervalExcluded (runQ 95357623 52 1) 5574447210033710837791865049846458568142972009348396482555 :=
  intervalExcluded_join _ 2230347168464137534083848667934197495881419737925639208955 _ _ widereplayChain83 rw84 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw85 : intervalExcluded (runQ 119161807 162 3) 13932414083024723893977942297997200235649395207290025410570 :=
  replay_one 119161807 162 3 3 3 10917 192 24 13932414083024723893977942297997200235649395207290025410570
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 119161807 (runP 119161807 162) 3 192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 119161807 162) (runQ 119161807 162 3) 3 192 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain85 : intervalExcluded (runQ 95357623 52 1) 13932414083024723893977942297997200235649395207290025410570 :=
  intervalExcluded_join _ 5574447210033710837791865049846458568142972009348396482555 _ _ widereplayChain84 rw85 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw86 : intervalExcluded (runQ 74439901 164 3) 34814091902160101590941886970432534102773975219779739320330 :=
  replay_one 74439901 164 3 3 3 8628 194 24 34814091902160101590941886970432534102773975219779739320330
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 74439901 (runP 74439901 164) 3 194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 74439901 164) (runQ 74439901 164 3) 3 194 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain86 : intervalExcluded (runQ 95357623 52 1) 34814091902160101590941886970432534102773975219779739320330 :=
  intervalExcluded_join _ 13932414083024723893977942297997200235649395207290025410570 _ _ widereplayChain85 rw86 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw87 : intervalExcluded (runQ 93019481 167 1) 87006799222509321416123017873177898712004891979928137891835 :=
  replay_one 93019481 167 1 3 2 9645 195 6 87006799222509321416123017873177898712004891979928137891835
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 93019481 (runP 93019481 167) 3 195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 93019481 167) (runQ 93019481 167 1) 2 195 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain87 : intervalExcluded (runQ 95357623 52 1) 87006799222509321416123017873177898712004891979928137891835 :=
  intervalExcluded_join _ 34814091902160101590941886970432534102773975219779739320330 _ _ widereplayChain86 rw87 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw88 : intervalExcluded (runQ 116239957 168 1) 217452655972830399978458678011510952197933764595751541800955 :=
  replay_one 116239957 168 1 3 2 10782 196 6 217452655972830399978458678011510952197933764595751541800955
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 116239957 (runP 116239957 168) 3 196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 116239957 168) (runQ 116239957 168 1) 2 196 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain88 : intervalExcluded (runQ 95357623 52 1) 217452655972830399978458678011510952197933764595751541800955 :=
  intervalExcluded_join _ 87006799222509321416123017873177898712004891979928137891835 _ _ widereplayChain87 rw88 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw89 : intervalExcluded (runQ 72385513 168 3) 541652714334911275455338317345215128734636854357567010242570 :=
  replay_one 72385513 168 3 3 3 8508 198 24 541652714334911275455338317345215128734636854357567010242570
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 72385513 (runP 72385513 168) 3 198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 72385513 168) (runQ 72385513 168 3) 3 198 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain89 : intervalExcluded (runQ 95357623 52 1) 541652714334911275455338317345215128734636854357567010242570 :=
  intervalExcluded_join _ 217452655972830399978458678011510952197933764595751541800955 _ _ widereplayChain88 rw89 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw90 : intervalExcluded (runQ 90385571 171 1) 1352690278477707020363841002589191390507066229087926264791035 :=
  replay_one 90385571 171 1 3 2 9508 199 6 1352690278477707020363841002589191390507066229087926264791035
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 90385571 (runP 90385571 171) 3 199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 90385571 171) (runQ 90385571 171 1) 2 199 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain90 : intervalExcluded (runQ 95357623 52 1) 1352690278477707020363841002589191390507066229087926264791035 :=
  intervalExcluded_join _ 541652714334911275455338317345215128734636854357567010242570 _ _ widereplayChain89 rw90 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw91 : intervalExcluded (runQ 112962397 170 3) 3381140032969184784682663381732871185013396589053429216706570 :=
  replay_one 112962397 170 3 3 3 10629 200 24 3381140032969184784682663381732871185013396589053429216706570
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 112962397 (runP 112962397 170) 3 200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 112962397 170) (runQ 112962397 170 3) 3 200 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain91 : intervalExcluded (runQ 95357623 52 1) 3381140032969184784682663381732871185013396589053429216706570 :=
  intervalExcluded_join _ 1352690278477707020363841002589191390507066229087926264791035 _ _ widereplayChain90 rw91 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw92 : intervalExcluded (runQ 70591363 174 1) 8451636642276976149846067115120182120551880232528438582312955 :=
  replay_one 70591363 174 1 3 2 8402 202 6 8451636642276976149846067115120182120551880232528438582312955
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 70591363 (runP 70591363 174) 3 202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 70591363 174) (runQ 70591363 174 1) 2 202 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain92 : intervalExcluded (runQ 95357623 52 1) 8451636642276976149846067115120182120551880232528438582312955 :=
  intervalExcluded_join _ 3381140032969184784682663381732871185013396589053429216706570 _ _ widereplayChain91 rw92 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw93 : intervalExcluded (runQ 88217933 173 3) 21123998272954022701891116879983618201525410222698723509534730 :=
  replay_one 88217933 173 3 3 3 9393 203 24 21123998272954022701891116879983618201525410222698723509534730
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 88217933 (runP 88217933 173) 3 203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 88217933 173) (runQ 88217933 173 3) 3 203 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain93 : intervalExcluded (runQ 95357623 52 1) 21123998272954022701891116879983618201525410222698723509534730 :=
  intervalExcluded_join _ 8451636642276976149846067115120182120551880232528438582312955 _ _ widereplayChain92 rw93 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw94 : intervalExcluded (runQ 110270887 176 1) 52809263317133222642060090793024273750588822757745996500828155 :=
  replay_one 110270887 176 1 3 2 10501 204 6 52809263317133222642060090793024273750588822757745996500828155
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 110270887 (runP 110270887 176) 3 204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 110270887 176) (runQ 110270887 176 1) 2 204 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain94 : intervalExcluded (runQ 95357623 52 1) 52809263317133222642060090793024273750588822757745996500828155 :=
  intervalExcluded_join _ 21123998272954022701891116879983618201525410222698723509534730 _ _ widereplayChain93 rw94 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw95 : intervalExcluded (runQ 68755663 176 3) 131709683695972228175926551794748135718368934462214469173903370 :=
  replay_one 68755663 176 3 3 3 8292 206 24 131709683695972228175926551794748135718368934462214469173903370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 68755663 (runP 68755663 176) 3 206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 68755663 176) (runQ 68755663 176 3) 3 206 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain95 : intervalExcluded (runQ 95357623 52 1) 131709683695972228175926551794748135718368934462214469173903370 :=
  intervalExcluded_join _ 52809263317133222642060090793024273750588822757745996500828155 _ _ widereplayChain94 rw95 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw96 : intervalExcluded (runQ 85921889 177 3) 329187279388184665935506538725722129976424802940542259466076170 :=
  replay_one 85921889 177 3 3 3 9270 207 24 329187279388184665935506538725722129976424802940542259466076170
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 85921889 (runP 85921889 177) 3 207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 85921889 177) (runQ 85921889 177 3) 3 207 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain96 : intervalExcluded (runQ 95357623 52 1) 329187279388184665935506538725722129976424802940542259466076170 :=
  intervalExcluded_join _ 131709683695972228175926551794748135718368934462214469173903370 _ _ widereplayChain95 rw96 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw97 : intervalExcluded (runQ 107397403 180 1) 822930205990384173371606570443568484838513619285092814437744635 :=
  replay_one 107397403 180 1 3 2 10364 208 6 822930205990384173371606570443568484838513619285092814437744635
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 107397403 (runP 107397403 180) 3 208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 107397403 180) (runQ 107397403 180 1) 2 208 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain97 : intervalExcluded (runQ 95357623 52 1) 822930205990384173371606570443568484838513619285092814437744635 :=
  intervalExcluded_join _ 329187279388184665935506538725722129976424802940542259466076170 _ _ widereplayChain96 rw97 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw98 : intervalExcluded (runQ 66920683 180 3) 2051112965783993876068616836158364684578768673106942180364124170 :=
  replay_one 66920683 180 3 3 3 8181 209 24 2051112965783993876068616836158364684578768673106942180364124170
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 66920683 (runP 66920683 180) 3 209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 66920683 180) (runQ 66920683 180 3) 3 209 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain98 : intervalExcluded (runQ 95357623 52 1) 2051112965783993876068616836158364684578768673106942180364124170 :=
  intervalExcluded_join _ 822930205990384173371606570443568484838513619285092814437744635 _ _ widereplayChain97 rw98 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw99 : intervalExcluded (runQ 83634443 181 3) 5126776438412094094748249920656879433989518833845380468933918730 :=
  replay_one 83634443 181 3 3 3 9146 211 24 5126776438412094094748249920656879433989518833845380468933918730
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 83634443 (runP 83634443 181) 3 211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 83634443 181) (runQ 83634443 181 3) 3 211 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain99 : intervalExcluded (runQ 95357623 52 1) 5126776438412094094748249920656879433989518833845380468933918730 :=
  intervalExcluded_join _ 2051112965783993876068616836158364684578768673106942180364124170 _ _ widereplayChain98 rw99 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw100 : intervalExcluded (runQ 104510449 182 3) 12812943765311351469690260056423520261505429637861929908090961930 :=
  replay_one 104510449 182 3 3 3 10224 212 24 12812943765311351469690260056423520261505429637861929908090961930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 104510449 (runP 104510449 182) 3 212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 104510449 182) (runQ 104510449 182 3) 3 212 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain100 : intervalExcluded (runQ 95357623 52 1) 12812943765311351469690260056423520261505429637861929908090961930 :=
  intervalExcluded_join _ 5126776438412094094748249920656879433989518833845380468933918730 _ _ widereplayChain99 rw100 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw101 : intervalExcluded (runQ 130624511 183 3) 32029036901645959792545174910370057697441121323488365833365749770 :=
  replay_one 130624511 183 3 3 3 11430 213 24 32029036901645959792545174910370057697441121323488365833365749770
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 130624511 (runP 130624511 183) 3 213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 130624511 183) (runQ 130624511 183 3) 3 213 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain101 : intervalExcluded (runQ 95357623 52 1) 32029036901645959792545174910370057697441121323488365833365749770 :=
  intervalExcluded_join _ 12812943765311351469690260056423520261505429637861929908090961930 _ _ widereplayChain100 rw101 (by decide +kernel)
#print axioms widereplayChain101
end Erdos287
