
local done,bad,entered,cleared=false,false,false,false
local visits=0
local stamps={}
local function require_value(ok, message)
    if not ok then print('FAIL '..message);bad=true;done=true end
end

print('VARIANT baseline')
local started=0
local main_started=0
local main_ended=false
local calls=0
local markers=0
local stores=0
emu.addMemoryCallback(function()
    main_started=emu.getState().masterClock
end,emu.callbackType.exec,8421961,8421961)
emu.addMemoryCallback(function()
    started=emu.getState().masterClock
end,emu.callbackType.exec,8422142,8422142)
emu.addMemoryCallback(function()
    calls=calls+1
    local state=emu.getState()
    require_value(state['cpu.a']==128,'kernel length')
    require_value(state['cpu.x']==1280,'kernel pointer')
    require_value(emu.read16(state['cpu.sp']+3,emu.memType.snesMemory,false)==(calls%2==1 and 6 or 7),'kernel shift count')
    for i=0,127 do
        require_value(emu.read16(8258816+2*i,emu.memType.snesMemory,false)==3,'kernel input word')
    end
end,emu.callbackType.exec,8422081,8422081)
emu.addMemoryCallback(function()
    markers=markers+1
    require_value(calls==markers,'kernel call count')
    require_value(stores==128*markers,'128 stores per call')
    print('TIMING '..markers..' '..(emu.getState().masterClock-started))
end,emu.callbackType.exec,8422143,8422143)
emu.addMemoryCallback(function()
    local state=emu.getState()
    require_value(state['cpu.y']==1280+2*(stores%128),'store pointer')
    require_value(state['cpu.a']==(calls%2==1 and 192 or 384),'shift result')
    stores=stores+1
end,emu.callbackType.exec,8422130,8422130)
emu.addMemoryCallback(function()
    if main_ended then return end
    main_ended=true
    require_value(calls==6 and markers==6,'six timed calls')
    print('MAIN_TIMING '..(emu.getState().masterClock-main_started))
end,emu.callbackType.exec,8421958,8421958)

-- repeat 1
emu.addMemoryCallback(function() cleared=true end,emu.callbackType.exec,8421824,8421824)

emu.addMemoryCallback(function()
    if not entered then
        entered=true
        local s=emu.getState()
        require_value(cleared,'main reached before RAM-clear checkpoint')
        require_value(s['cpu.a']==0 and s['cpu.x']==0 and s['cpu.y']==0,'entry A/X/Y')
        require_value(s['cpu.d']==0 and s['cpu.dbr']==0x7e and s['cpu.k']==128,'entry D/DBR/PBR')
        require_value(s['cpu.sp']==0x04fc and not s['cpu.emulationMode'],'entry stack/native mode')
        require_value((s['cpu.ps'] & 0x3c)==4,'entry M/X/decimal/IRQ flags')
        print('ENTRY A=0 X=0 Y=0 D=0 DBR=7E PBR=80 S=04FC native A16 X16')
    end
end,emu.callbackType.exec,8421961,8421961)
local observed_abort=false

emu.addMemoryCallback(function()
    if done then return end
    require_value(entered,'exit before main')
    require_value(not false or observed_abort,'expected abort was not reached')
    local actual_return=emu.getState()['cpu.a']
    require_value(actual_return==0,'return value '..actual_return..', expected 0')
    require_value(emu.getState()['cpu.sp']==0x04ff,'stack balance at main exit')
    done=true
end,emu.callbackType.exec,8421958,8421958)

emu.addEventCallback(function()
    if done then
        if not bad then
            print('PASS')
            if #stamps>1 then
                local deltas={}
                for i=2,#stamps do deltas[#deltas+1]=stamps[i]-stamps[i-1] end
                print('LOOP_MASTER_CLOCK_DELTAS '..table.concat(deltas,','))
            end
        end
        emu.stop(bad and 1 or 0)
    end
end,emu.eventType.endFrame)
