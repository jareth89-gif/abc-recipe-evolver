# EPFL 2027 Session Handoff State (Pre-Restart Backup)
Generated: 2026-12-08T14:05:00-06:00

## 1. Verified Best Records
- **Priority (NEW #1 OVERALL):** 68 LUT-6 / 12 lev / 403 edges (pushed to PR #105 commit 1ef7c8af41c4b7a504cfe5af7b7592e0a9065838, SHA-256 9791c85fc5986936e91b0e58de93f02b4c181f6b960bb96044ff227327cfe394, stock ABC cec verified vs priority.aig in 0.05s and vs PR #106 in 0.02s).
- **Arbiter:** 237 LUT-6 / 35 lev (pr104_arbiter_size_2027.blif, 1234 edges achieved on 5-ring DP).
- **Voter:** 980 LUT-6 / 12 lev (pr45_voter_size_2027.blif, 5868 edges after trimming 12 vacuous edges).
- **Max:** 510 LUT-6 / 67 lev (pr106_max_size_2027.blif).

## 2. Remote 32-Core AMD EPYC 9655 Pod (Survives PC Restart)
- **SSH:** ssh -p 46151 -i ~/.ssh/id_ed25519 root@213.173.105.95
- **Hostname / Tailscale:** cd08b050603 / unpod-epyc-9655 (100.82.209.11)
- **Python / ABC:** /usr/bin/python3.13 (pysat, ortools 9.15.6755, z3, 
umpy) + /workspace/epfl/abc
- **Completed Pod Run:** /workspace/epfl/results/epyc_arbiter_4to3_result.json (240 convex 4->3 Arbiter windows in 87.12s: 217 UNSAT_PROVEN, 22 MAX_ITERS, 1 TIMEOUT, found=False).
- **Active Detached Pod Jobs (
ohup):**
  1. epyc_arbiter_deep.py (10 cores, PID 36749): 220 windows (23 MAX_ITERS/TIMEOUT 4->3 retries @ 90s + 5->4 cross-seam windows @ 60s) -> /workspace/epfl/results/epyc_arbiter_deep.log & epyc_arbiter_deep_result.json
  2. epyc_max_dcsat.py (10 cores, PID 36750): 171 top-seam windows (3->2, 4->3, 5->4) -> /workspace/epfl/results/epyc_max_dcsat.log & epyc_max_deep_result.json
  3. epyc_voter_dcsat.py (12 cores): 360 convex 3->2 and 4->3 windows centered on the 12 five-input nodes @ 45s/window -> /workspace/epfl/results/epyc_voter_dcsat.log & epyc_voter_dc_sat_result.json

## 3. Saved Crew Polls & Registries (Committed in This Folder)
- ound1_crew_poll.json — Full verbatim Round 1 poll (Claude Code TASK_CLAUDE-CODE_1796758402304, Quinn timeout, Router 401)
- ound2_crew_poll.json — Full verbatim Round 2 poll (Claude Code TASK_CLAUDE-CODE_1796759307231, Engine Router groq_lpu:openai/gpt-oss-120b, Quinn timeout)
- idea_registry.json — Tested ideas, kept/dropped filter audit, active worker tracking
- All completed result JSONs: priority_dc_sat_result.json, priority_dc_sat_pass2_result.json, priority_constructive_result.json, rbiter_5ring_result.json, rbiter_dc_sat_result.json, epyc_arbiter_4to3_result.json, oter_subcircuit_result.json, oter_dc_sat_result.json, oter_gpc_ilp_result.json, max_dc_sat_result.json

## 4. Resume Commands After PC Restart
1. Check pod jobs: ssh -p 46151 -i ~/.ssh/id_ed25519 root@213.173.105.95 "ps -ef | grep epyc_ | grep -v grep; tail -n 5 /workspace/epfl/results/*.log"
2. Pull finished pod JSON/BLIFs: scp -P 46151 -i ~/.ssh/id_ed25519 root@213.173.105.95:/workspace/epfl/results/*.json .
3. Restart 15-minute repeating crew loop (*/15 * * * *) if not already running.
