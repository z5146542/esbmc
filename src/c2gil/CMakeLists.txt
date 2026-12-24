add_executable(c2gil c2gil.cpp clang_options.cpp)

target_include_directories(c2gil
    PRIVATE ${CMAKE_CURRENT_SOURCE_DIR}
    PRIVATE ${CMAKE_CURRENT_BINARY_DIR}
)

target_link_libraries(c2gil PRIVATE
    goto2gil clangcfrontend clangcppfrontend langapi clibs filesystem
    ESBMC::boost ${OS_INCLUDE_LIBS})
