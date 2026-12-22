module

public import LucasHalf
public import WideReplay66

@[expose] public section

namespace Erdos287

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw66 : intervalExcluded (runQ 111376019 139 1) 388088784522766477358362788673926733032647410319355 :=
  replay_one 111376019 139 1 3 2 10554 167 6 388088784522766477358362788673926733032647410319355
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 111376019 (runP 111376019 139) 3 167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 111376019 139) (runQ 111376019 139 1) 2 167 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain66 : intervalExcluded (runQ 95357623 52 1) 388088784522766477358362788673926733032647410319355 :=
  intervalExcluded_join _ 155385994707867407136771372872031750224802889072635 _ _ widereplayChain65 rw66 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw67 : intervalExcluded (runQ 69480881 139 3) 968422139594017250845555874094628975401253795266570 :=
  replay_one 69480881 139 3 3 3 8336 169 24 968422139594017250845555874094628975401253795266570
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 69480881 (runP 69480881 139) 3 169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 69480881 139) (runQ 69480881 139 3) 3 169 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain67 : intervalExcluded (runQ 95357623 52 1) 968422139594017250845555874094628975401253795266570 :=
  intervalExcluded_join _ 388088784522766477358362788673926733032647410319355 _ _ widereplayChain66 rw67 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw68 : intervalExcluded (runQ 86846797 142 1) 2420935364006892157820568491342353630115619342909435 :=
  replay_one 86846797 142 1 3 2 9320 170 6 2420935364006892157820568491342353630115619342909435
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 86846797 (runP 86846797 142) 3 170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 86846797 142) (runQ 86846797 142 1) 2 170 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain68 : intervalExcluded (runQ 95357623 52 1) 2420935364006892157820568491342353630115619342909435 :=
  intervalExcluded_join _ 968422139594017250845555874094628975401253795266570 _ _ widereplayChain67 rw68 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw69 : intervalExcluded (runQ 108441209 141 3) 6045799427324014492478778515423449883943942603407370 :=
  replay_one 108441209 141 3 3 3 10414 171 24 6045799427324014492478778515423449883943942603407370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 108441209 (runP 108441209 141) 3 171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 108441209 141) (runQ 108441209 141 3) 3 171 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain69 : intervalExcluded (runQ 95357623 52 1) 6045799427324014492478778515423449883943942603407370 :=
  intervalExcluded_join _ 2420935364006892157820568491342353630115619342909435 _ _ widereplayChain68 rw69 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw70 : intervalExcluded (runQ 67719419 145 1) 15101935081115334528527536091714306324869587968983035 :=
  replay_one 67719419 145 1 3 2 8230 173 6 15101935081115334528527536091714306324869587968983035
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 67719419 (runP 67719419 145) 3 173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 67719419 145) (runQ 67719419 145 1) 2 173 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain70 : intervalExcluded (runQ 95357623 52 1) 15101935081115334528527536091714306324869587968983035 :=
  intervalExcluded_join _ 6045799427324014492478778515423449883943942603407370 _ _ widereplayChain69 rw70 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw71 : intervalExcluded (runQ 84522913 146 1) 37698478925011431752556204039031354783250633625436155 :=
  replay_one 84522913 146 1 3 2 9194 174 6 37698478925011431752556204039031354783250633625436155
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 84522913 (runP 84522913 146) 3 174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 84522913 146) (runQ 84522913 146 1) 2 174 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain71 : intervalExcluded (runQ 95357623 52 1) 37698478925011431752556204039031354783250633625436155 :=
  intervalExcluded_join _ 15101935081115334528527536091714306324869587968983035 _ _ widereplayChain70 rw71 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw72 : intervalExcluded (runQ 105627329 147 1) 94222726001214577885840275169453607284125154735554555 :=
  replay_one 105627329 147 1 3 2 10278 175 6 94222726001214577885840275169453607284125154735554555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 105627329 (runP 105627329 147) 3 175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 105627329 147) (runQ 105627329 147 1) 2 175 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain72 : intervalExcluded (runQ 95357623 52 1) 94222726001214577885840275169453607284125154735554555 :=
  intervalExcluded_join _ 37698478925011431752556204039031354783250633625436155 _ _ widereplayChain71 rw72 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw73 : intervalExcluded (runQ 131987689 146 3) 235473905738552251534497549260954331584873182967889930 :=
  replay_one 131987689 146 3 3 3 11489 176 24 235473905738552251534497549260954331584873182967889930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 131987689 (runP 131987689 146) 3 176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 131987689 146) (runQ 131987689 146 3) 3 176 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain73 : intervalExcluded (runQ 95357623 52 1) 235473905738552251534497549260954331584873182967889930 :=
  intervalExcluded_join _ 94222726001214577885840275169453607284125154735554555 _ _ widereplayChain72 rw73 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw74 : intervalExcluded (runQ 82389553 148 3) 587951497111626975181626739845577801811242656318095370 :=
  replay_one 82389553 148 3 3 3 9077 178 24 587951497111626975181626739845577801811242656318095370
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 82389553 (runP 82389553 148) 3 178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 82389553 148) (runQ 82389553 148 3) 3 178 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain74 : intervalExcluded (runQ 95357623 52 1) 587951497111626975181626739845577801811242656318095370 :=
  intervalExcluded_join _ 235473905738552251534497549260954331584873182967889930 _ _ widereplayChain73 rw74 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw75 : intervalExcluded (runQ 102916883 149 3) 1468878838022392264815695332983752653601721775208529930 :=
  replay_one 102916883 149 3 3 3 10145 179 24 1468878838022392264815695332983752653601721775208529930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 102916883 (runP 102916883 149) 3 179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 102916883 149) (runQ 102916883 149 3) 3 179 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain75 : intervalExcluded (runQ 95357623 52 1) 1468878838022392264815695332983752653601721775208529930 :=
  intervalExcluded_join _ 587951497111626975181626739845577801811242656318095370 _ _ widereplayChain74 rw75 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw76 : intervalExcluded (runQ 128536789 150 3) 3669076710561656085481080007135804050035106520991006730 :=
  replay_one 128536789 150 3 3 3 11338 180 24 3669076710561656085481080007135804050035106520991006730
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 128536789 (runP 128536789 150) 3 180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 128536789 150) (runQ 128536789 150 3) 3 180 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain76 : intervalExcluded (runQ 95357623 52 1) 3669076710561656085481080007135804050035106520991006730 :=
  intervalExcluded_join _ 1468878838022392264815695332983752653601721775208529930 _ _ widereplayChain75 rw76 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw77 : intervalExcluded (runQ 80295361 152 3) 9168109497779369240087370716654574659487749947648901130 :=
  replay_one 80295361 152 3 3 3 8961 182 24 9168109497779369240087370716654574659487749947648901130
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 80295361 (runP 80295361 152) 3 182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 80295361 152) (runQ 80295361 152 3) 3 182 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain77 : intervalExcluded (runQ 95357623 52 1) 9168109497779369240087370716654574659487749947648901130 :=
  intervalExcluded_join _ 3669076710561656085481080007135804050035106520991006730 _ _ widereplayChain76 rw77 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw78 : intervalExcluded (runQ 100330859 155 1) 22911517922393118285778505661202496663936499450443202555 :=
  replay_one 100330859 155 1 3 2 10017 183 6 22911517922393118285778505661202496663936499450443202555
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 100330859 (runP 100330859 155) 3 183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 100330859 155) (runQ 100330859 155 1) 2 183 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain78 : intervalExcluded (runQ 95357623 52 1) 22911517922393118285778505661202496663936499450443202555 :=
  intervalExcluded_join _ 9168109497779369240087370716654574659487749947648901130 _ _ widereplayChain77 rw78 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw79 : intervalExcluded (runQ 125357719 154 3) 57253284865802261886392971257565566719531208876669009930 :=
  replay_one 125357719 154 3 3 3 11197 184 24 57253284865802261886392971257565566719531208876669009930
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 125357719 (runP 125357719 154) 3 184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 125357719 154) (runQ 125357719 154 3) 3 184 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain79 : intervalExcluded (runQ 95357623 52 1) 57253284865802261886392971257565566719531208876669009930 :=
  intervalExcluded_join _ 22911517922393118285778505661202496663936499450443202555 _ _ widereplayChain78 rw79 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw80 : intervalExcluded (runQ 78248971 156 3) 142951249044947924812919383210445351541061869416606597130 :=
  replay_one 78248971 156 3 3 3 8846 186 24 142951249044947924812919383210445351541061869416606597130
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 78248971 (runP 78248971 156) 3 186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 78248971 156) (runQ 78248971 156 3) 3 186 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain80 : intervalExcluded (runQ 95357623 52 1) 142951249044947924812919383210445351541061869416606597130 :=
  intervalExcluded_join _ 57253284865802261886392971257565566719531208876669009930 _ _ widereplayChain79 rw80 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw81 : intervalExcluded (runQ 97776863 157 3) 357252613418948450748754744959194806705311058479514910730 :=
  replay_one 97776863 157 3 3 3 9889 187 24 357252613418948450748754744959194806705311058479514910730
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 97776863 (runP 97776863 157) 3 187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 97776863 157) (runQ 97776863 157 3) 3 187 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain81 : intervalExcluded (runQ 95357623 52 1) 357252613418948450748754744959194806705311058479514910730 :=
  intervalExcluded_join _ 142951249044947924812919383210445351541061869416606597130 _ _ widereplayChain80 rw81 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw82 : intervalExcluded (runQ 122204893 160 1) 893013256046738983562345285939081328873850666147999907835 :=
  replay_one 122204893 160 1 3 2 11055 188 6 893013256046738983562345285939081328873850666147999907835
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 122204893 (runP 122204893 160) 3 188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 122204893 160) (runQ 122204893 160 1) 2 188 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain82 : intervalExcluded (runQ 95357623 52 1) 893013256046738983562345285939081328873850666147999907835 :=
  intervalExcluded_join _ 357252613418948450748754744959194806705311058479514910730 _ _ widereplayChain81 rw82 (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rw83 : intervalExcluded (runQ 76303273 162 1) 2230347168464137534083848667934197495881419737925639208955 :=
  replay_one 76303273 162 1 3 2 8736 190 6 2230347168464137534083848667934197495881419737925639208955
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide +kernel) (lucasChecks_of_half 76303273 (runP 76303273 162) 3 190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (lucasChecks_of_half (runP 76303273 162) (runQ 76303273 162 1) 2 190 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem widereplayChain83 : intervalExcluded (runQ 95357623 52 1) 2230347168464137534083848667934197495881419737925639208955 :=
  intervalExcluded_join _ 893013256046738983562345285939081328873850666147999907835 _ _ widereplayChain82 rw83 (by decide +kernel)
#print axioms widereplayChain83
end Erdos287
